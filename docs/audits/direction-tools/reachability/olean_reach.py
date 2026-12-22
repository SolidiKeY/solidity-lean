#!/usr/bin/env python3
"""The reachability census of reach.py on the compiled declaration graph.

    olean_reach.py [--base REV] [--out DIR] [--needed FILE] [--dead FILE] [--jobs N]
                   [--partial]

Needs a build of REV (default HEAD) in .lake/build (after a cache fetch, run
scripts/ci/restore-lake-artifacts.py); an .olean older than its source is not detected. Writes, under --out (default .lake/olean-graph):
- reach.json, unreachable.csv: reach.py's formats, `graph` describing the compiled graph;
- compiled-cone.json: the headline cone (variant B roots of reach.py --cone) by declaration, and
  what still uses dead-modules.txt: `dead_uses` (listed module: the listed ones it needs) and
  `outside_uses` (the same for a module outside Solidity/ that no root needs, as in Bridge/);
- dead-modules.txt: the Solidity/ modules that neither a census root nor a headline root
  needs when every kept module stays whole; a module without a source node, or read from disk by
  check-testsuite.sh, is kept.
reach.py still supplies the source nodes, roots and accounting; only its lexical edges are
replaced.

Edges, from the module that owns them:
- compiled: OleanExport.lean, every constant's uses;
- source: the .ilean references, by line (`simp [foo]` with a `rfl` lemma, `unfold foo` and
  `example` leave no trace in a constant);
- syntax: a `syntax`/`notation` declaration is used by a declaration whose text holds all of
  its mandatory tokens and whose module imports it.
Registrations are rules, not edges: an instance, simp or ext lemma, macro, elaborator, ...
becomes reachable once everything it must match (OleanExport.lean, `triggerOf`) is reachable and
a reachable module imports it. `lexical` in reach.json is the closure without these rules,
`implicit_sensitivity` the closure with them; `unreachable` uses the latter, as reach.py does.
A module with no .olean (Bridge/, tests/, scripts) keeps reach.py's lexical edges.

--needed / --dead FILE (one module per line) check a deletion slice at module grain, where a
kept module keeps all its declarations: exit 1 when a needed module is unreachable, or a dead
one is reachable, from the census and headline roots.
"""
import argparse
import bisect
import collections as C
import csv
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPORT = HERE / 'OleanExport.lean'
LIB = ROOT / '.lake/build/lib/lean'
WORK = ROOT / '.lake/olean-graph'


def load_reach(base):
    """reach.py with quality.py's faster, equal `clean`, reading its sources at `base`."""
    sys.path.insert(0, str(ROOT / 'scripts/hygiene'))
    spec = importlib.util.spec_from_file_location('quality', ROOT / 'scripts/hygiene/quality.py')
    quality = importlib.util.module_from_spec(spec); spec.loader.exec_module(quality)
    r = quality.reach_module(); r.BASE = base
    return r


# ---- Compiled rows ------------------------------------------------------------------------

def exporter():
    """The native exporter, rebuilt when OleanExport.lean or the toolchain changes."""
    key = hashlib.sha256(EXPORT.read_bytes() + (ROOT / 'lean-toolchain').read_bytes()).hexdigest()[:16]
    d = WORK / ('export-' + key); out = d / 'export'
    if out.exists(): return out
    d.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(d))
    (d / 'Main.lean').write_text('import OleanExport\n'
                                 'unsafe def main (args : List String) : IO UInt32 := OleanGraph.run args\n')
    run = lambda *a: subprocess.run([str(x) for x in a], cwd=ROOT, env=env, check=True)
    run('lean', '-R', HERE, '-o', d / 'OleanExport.olean', '-c', d / 'Export.c', EXPORT)
    run('lean', '-R', d, '-c', d / 'Main.c', d / 'Main.lean')
    run('leanc', '-O2', '-o', d / 'export.tmp', d / 'Main.c', d / 'Export.c')
    (d / 'export.tmp').rename(out)
    return out


def start_export(jobs, sources):
    """Start the exporter on every built .olean; `sources` are the tracked Lean texts."""
    WORK.mkdir(parents=True, exist_ok=True)
    have = sorted((p.relative_to(LIB).with_suffix('').as_posix().replace('/', '.'), p) for p in LIB.rglob('*.olean'))
    line = lambda mp: '%s\t%s\n' % mp
    (WORK / 'all.tsv').write_text(''.join(map(line, have)))
    sets = sorted({x for t in sources for x in re.findall(r'^register_simp_attr\s+(\S+)', t, re.M)})
    exe, procs = exporter(), []
    for k in range(jobs):
        shard, out = WORK / f'shard{k}.tsv', WORK / f'rows{k}.ndjson'
        shard.write_text(''.join(map(line, have[k::jobs])))
        procs.append((out, subprocess.Popen([exe, WORK / 'all.tsv', shard, out, *sets], cwd=ROOT)))
    return len(have), procs


def finish_export(started, modules):
    """{module: exporter row} of the tracked modules; a stale .olean of a deleted one is dropped."""
    (expected, procs), rows, seen = started, {}, 0
    if any([p.wait() for _, p in procs]): raise SystemExit('olean_reach: the exporter failed')
    for out, _ in procs:
        with out.open() as f:
            for text in f:
                row = json.loads(text); seen += 1
                if row['module'] in modules: rows[row['module']] = row
        out.unlink()
    if seen != expected: raise SystemExit('olean_reach: exporter rows are missing')
    return rows


# ---- The graph ----------------------------------------------------------------------------

class Graph:
    """Vertices: reach.py's nodes 0..n-1, then per module a context vertex (source outside every
    node: open, variable, attribute, initialize) and a visibility vertex (some reachable
    declaration imports the module), then constants with no source node of their own."""

    def __init__(self, nodes, modules, texts, lexical, rows):
        self.nodes, self.modules, self.rows = nodes, modules, rows
        self.edges, self.rules = [set() for _ in nodes], []
        self.stats = C.Counter(); self.undecoded = C.Counter()
        self.bymod = C.defaultdict(list)
        for i, n in enumerate(nodes): self.bymod[n['module']].append(i)
        self.context = {m: self.vertex() for m in modules}
        self.visible = {m: self.vertex() for m in modules}
        for m, v in modules.items():
            for i in self.bymod[m]: self.edges[i].add(self.context[m])
            self.edges[self.context[m]].add(self.visible[m])
            self.edges[self.visible[m]].update(self.visible[d] for d in v['imports'] if d in modules)
        self.imports = self.import_closures()
        self.place_constants()
        self.compiled_edges()
        for m in modules:
            if m not in rows:
                for i in self.bymod[m]: self.edges[i].update(lexical[i])
                self.stats['modules_with_lexical_edges'] += 1
        self.source_edges()
        self.syntax_edges(texts)

    def vertex(self):
        self.edges.append(set()); return len(self.edges) - 1

    def import_closures(self):
        order, out = [], {}
        state = {}
        for root in self.modules:
            stack = [(root, False)]
            while stack:
                m, done = stack.pop()
                if done: order.append(m); continue
                if m in state: continue
                state[m] = True; stack.append((m, True))
                stack.extend((d, False) for d in self.modules[m]['imports'] if d in self.modules and d not in state)
        for m in order:
            acc = {m}
            for d in self.modules[m]['imports']:
                if d in out: acc |= out[d]
            out[m] = acc
        return out

    def place_constants(self):
        """Constant -> vertex, by the line of its name; source text without a node of its own
        (deriving, initialize, macro_rules) gets one vertex per source range."""
        self.home, self.byname, self.owner = {}, C.defaultdict(list), {}
        self.lines, self.ranges = {}, {}
        for m, row in self.rows.items():
            ids = sorted(self.bymod[m], key=lambda i: self.nodes[i]['start'])
            starts = [self.nodes[i]['start'] for i in ids]
            self.lines[m] = (starts, ids); self.ranges[m] = extra = {}
            named = {}
            for name, _, span, _, _ in row['constants']:
                self.byname[name].append(m)
                if span is None: continue
                first, last, line = span
                v = self.node_at(m, line)
                if v is None:
                    if (first, last) not in extra: extra[first, last] = self.vertex(); self.edges[extra[first, last]].add(self.context[m])
                    v = extra[first, last]
                self.home[m, name] = named[name] = v
                # reach.py may cut one command into several nodes (a `def` line in a quotation).
                for k in range(bisect.bisect_right(starts, first), bisect.bisect_right(starts, last)):
                    if ids[k] != v: self.edges[v].add(ids[k])
            covered = set(named.values())
            for name, _, span, _, _ in row['constants']:
                if span is None:
                    v = self.home[m, name] = self.vertex(); self.edges[v].add(self.context[m])
                    p = name
                    while '.' in p:
                        p = p.rpartition('.')[0]
                        if p in named: self.owner[v] = named[p]; break
                if span is None: continue
                first, last, _ = span
                for k in range(bisect.bisect_right(starts, first), bisect.bisect_right(starts, last)):
                    if ids[k] not in covered: self.edges[ids[k]].add(named[name])
            self.stats['constants'] += len(row['constants'])
            self.stats['declarations_without_constant'] += sum(
                self.nodes[i]['kind'] != 'command' and i not in covered for i in ids)
            for ext, count in row['undecoded']: self.undecoded[ext] += count

    def node_at(self, m, line):
        starts, ids = self.lines[m]
        k = bisect.bisect_right(starts, line) - 1
        return ids[k] if k >= 0 and line < starts[k] + self.nodes[ids[k]]['lines'] else None

    def at(self, m, line):
        v = self.node_at(m, line)
        if v is not None: return v
        best = min(((b - a, x) for (a, b), x in self.ranges[m].items() if a <= line <= b), default=None)
        return best[1] if best else self.context[m]

    def resolve(self, m, name):
        """Vertices of `name` as seen from `m`. Names declared twice keep every visible home."""
        homes = self.byname.get(name, ())
        if len(homes) > 1:
            homes = [h for h in homes if h in self.imports[m]]
            self.stats['ambiguous_names'] += len(homes) > 1
        return [(h, self.home[h, name]) for h in homes]

    def use(self, m, source, name):
        for h, v in self.resolve(m, name):
            self.edges[source].add(v)
            # Another module can only have met a generated constant (match_1, proof_1) by
            # unfolding its declaration; inside a module Lean shares and regenerates them.
            if h != m and v in self.owner: self.edges[source].add(self.owner[v])

    def compiled_edges(self):
        for m, row in self.rows.items():
            for name, _, _, uses, _ in row['constants']:
                v = self.home[m, name]
                for u in uses: self.use(m, v, u)
            # Entries nobody can read may be anything (a saved proof state): keep the module.
            if row['undecoded']: self.rules += [({self.visible[m]}, i) for i in self.bymod[m]]
            for kind, decl, trigger in row['registrations']:
                self.stats['registrations'] += 1; self.stats['registrations:' + kind] += 1
                if kind == 'parser': continue  # by its tokens, `syntax_edges`
                need = {self.visible[m]}
                for t in trigger or ():
                    need.update(v for _, v in self.resolve(m, t))
                for _, v in self.resolve(m, decl): self.rules.append((need, v))

    def source_edges(self):
        for m in self.rows:
            path = LIB / (m.replace('.', '/') + '.ilean')
            if not path.exists(): self.stats['modules_without_ilean'] += 1; continue
            for key, ref in json.loads(path.read_text())['references'].items():
                c = json.loads(key).get('c')
                if not c or (c['m'], c['n']) not in self.home: continue
                target = self.home[c['m'], c['n']]
                for line in {u[0] + 1 for u in ref['usages']}:
                    v = self.at(m, line)
                    if v != target: self.edges[v].add(target)

    def syntax_edges(self, texts):
        """Descriptor parsers by mandatory tokens; one with none acts wherever it is imported."""
        parsers = C.defaultdict(list)
        for m, row in self.rows.items():
            descr = {name: atoms for name, _, _, _, atoms in row['constants'] if atoms is not None}
            for name, atoms in descr.items():
                if atoms: parsers[m].append((tuple(sorted(set(atoms), key=len, reverse=True)), self.home[m, name]))
            for kind, decl, _ in row['registrations']:
                if kind == 'parser' and not descr.get(decl):
                    self.rules += [({self.visible[m]}, v) for _, v in self.resolve(m, decl)]
        for m in self.rows:
            whole = texts[self.modules[m]['path']]
            seen = {}
            present = lambda atoms: all(seen[a] if a in seen else seen.setdefault(a, a in whole) for a in atoms)
            active = [p for d in self.imports[m] for p in parsers.get(d, ()) if present(p[0])]
            if not active: continue
            rows, spans, rest = whole.splitlines(), [], []
            last = 0
            for start, i in zip(*self.lines[m]):
                end = start - 1 + self.nodes[i]['lines']
                spans.append((i, '\n'.join(rows[start - 1:end]))); rest += rows[last:start - 1]; last = max(last, end)
            spans.append((self.context[m], '\n'.join(rest + rows[last:])))
            for v, text in spans:
                self.edges[v].update(p for atoms, p in active if p != v and all(a in text for a in atoms))

    def close(self, roots, registrations=True, whole_modules=False, rules=None, beyond=frozenset()):
        """Reachable vertices outside the closed set `beyond`: least set closed under edges and,
        if asked, registration rules (`rules`, default all)."""
        rules = (self.rules if rules is None else rules) if registrations else []
        waiting, left = C.defaultdict(list), []
        for k, (need, _) in enumerate(rules):
            left.append(len(need))
            for v in need: waiting[v].append(k)
        whole = {self.context[m]: self.bymod[m] for m in self.modules} if whole_modules else {}
        extra = {self.context[m]: list(self.ranges[m].values()) for m in self.ranges} if whole_modules else {}
        seen, pending = set(), list(roots)
        while pending:
            v = pending.pop()
            if v in seen or v in beyond: continue
            seen.add(v); pending.extend(self.edges[v])
            pending.extend(whole.get(v, ())); pending.extend(extra.get(v, ()))
            for k in waiting.get(v, ()):
                left[k] -= 1
                if not left[k]: pending.append(rules[k][1])
        return seen

    def uses(self, users, targets, live):
        """{user: the other `targets` it needs}, for modules outside `live`, a set closed with
        whole modules; users without any are left out."""
        rules, out = [(need - live, v) for need, v in self.rules if v not in live], {}
        for m in users:
            seen = self.close([self.context[m]], whole_modules=True, rules=rules, beyond=live)
            found = ({self.nodes[i]['module'] for i in self.only_nodes(seen)} & targets) - {m}
            if found: out[m] = sorted(found)
        return out

    def only_nodes(self, seen): return {v for v in seen if v < len(self.nodes)}


# ---- Reports ------------------------------------------------------------------------------

def census(r, g, report, nodes, modules, texts):
    """reach.py's report and unreachable rows with the partitions of the compiled graph."""
    goal_names = {(x['module'], x['name']) for x in report['roots']['goal_declarations']}
    goals = {i for i, n in enumerate(nodes) if (n['module'], n['name']) in goal_names and n['kind'] != 'command'}
    tests = {i for m in report['roots']['test_modules'] for i in g.bymod[m]}
    everything = set(range(len(nodes)))
    totals = report['source_totals']['node_totals']
    def partitions(a, b):
        out = {'goals': r.counters(nodes, a, modules), 'tests_only': r.counters(nodes, b - a, modules),
               'neither': r.counters(nodes, everything - a - b, modules)}
        for counts in out.values():
            for key, v in counts.items():
                for metric in ('declarations', 'source_span_lines'):
                    v[metric + '_share'] = v.get(metric, 0) / totals[key].get(metric, 1)
        return out
    strict = [g.only_nodes(g.close(x, registrations=False)) for x in (goals, tests)]
    implicit = [g.only_nodes(g.close(x)) for x in (goals, tests)]
    report = dict(report, command='python3 -B docs/audits/direction-tools/reachability/olean_reach.py --base ' + r.BASE,
                  method='compiled constant graph with .ilean references, syntax tokens and registration rules (olean_reach.py)',
                  definitions=dict(report['definitions'],
                                   lexical='closure of the compiled graph without registration rules (key kept from reach.py)',
                                   implicit='the same closure with registration rules: instances, simp/ext lemmas, macros, elaborators and parsers whose trigger is reachable'),
                  limitations=['Lexical edges remain for modules without an .olean.',
                               'A registration is taken to act when everything it matches is reachable; it may not.',
                               'Namespaces that `open` needs and options set by `set_option` are not tracked.',
                               'No reachability fraction proves code removable; the build decides.'],
                  graph=dict(nodes=len(nodes), vertices=len(g.edges), candidate_edges=sum(map(len, g.edges)),
                             ambiguous_token_sites=g.stats['ambiguous_names'], rules=len(g.rules),
                             compiled_modules=len(g.rows), **{k: v for k, v in sorted(g.stats.items()) if k != 'ambiguous_names'},
                             undecoded_extensions=dict(sorted(g.undecoded.items())),
                             imports_outside_tracked_source=report['graph']['imports_outside_tracked_source']),
                  lexical=partitions(*strict), implicit_sensitivity=partitions(*implicit))
    touched, date = {}, None
    for line in r.git('log', r.BASE, '--format=@%cs', '--name-only', '--', '*.lean').splitlines():
        if line.startswith('@'): date = line[1:]
        elif line in texts and line not in touched: touched[line] = date
    dead, unreachable = everything - implicit[0] - implicit[1], []
    for m, v in modules.items():
        ids = [i for i in g.bymod[m] if i in dead]
        if ids:
            unreachable.append(dict(module=m, decls=sum(nodes[i]['kind'] != 'command' for i in ids),
                                    lines=sum(nodes[i]['lines'] for i in ids), last_touched=touched.get(v['path'], 'unknown'),
                                    generated=bool(v['generated_reasons']), path=v['path']))
    unreachable.sort(key=lambda x: (-x['lines'], x['module']))
    return report, unreachable, goals | tests


def headline_cone(r, g, nodes, modules, texts, lexical):
    """Declarations and modules of Solidity/ that variant B's roots (reach.py --cone) use."""
    sol = {m: dict(v, nl=texts[v['path']].count('\n')) for m, v in modules.items() if v['path'].startswith('Solidity/')}
    registry = r.goals(texts, {v['path']: m for m, v in modules.items()})
    names = r.declared(nodes, texts, modules)
    proofs = {x['proof']: names.get(x['proof'], []) for x in registry if x['proof']}
    variant, outside = r.cone_variant('B', sol, nodes, lexical, g.bymod, registry, proofs, frozenset(), ())
    seeds = {i for m in variant['roots'] if r.is_goal_module(m) for i in g.bymod[m]}
    seeds |= {i for p in variant['pinned_proofs'] for m, i in proofs[p['proof']] if m == p['module']}
    def size(ids):
        ids = {i for i in ids if nodes[i]['module'] in sol}; mods = {nodes[i]['module'] for i in ids}
        return dict(modules=len(mods), module_lines=sum(sol[m]['nl'] for m in mods),
                    declarations=sum(nodes[i]['kind'] != 'command' for i in ids),
                    source_span_lines=sum(nodes[i]['lines'] for i in ids))
    seen, pending = set(), list(seeds)
    while pending:
        i = pending.pop()
        if i not in seen: seen.add(i); pending.extend(lexical[i])
    cones = dict(compiled=g.close(seeds, registrations=False), compiled_with_registrations=g.close(seeds),
                 whole_modules=g.close(seeds, whole_modules=True))
    cones = {k: g.only_nodes(v) for k, v in cones.items()}
    keep = {nodes[i]['module'] for i in cones['compiled_with_registrations']}
    return seeds, dict(schema=1, base=r.BASE, roots=variant['roots'], proofs_not_found=variant['proofs_not_found'], seeds=len(seeds),
                total=size(range(len(nodes))), import_cone=dict(modules=len(sol) - len(outside), module_lines=sum(v['nl'] for m, v in sol.items()) - sum(sol[m]['nl'] for m in outside)),
                lexical=size(seen), **{k: size(v) for k, v in cones.items()},
                modules=sorted(m for m in keep if m in sol))


def script_read(script, modules):
    """Modules check-testsuite.sh reads from disk by directory. Their reports look `N.f.proved` up by
    name (`#solkey_obligations`), so no edge leads from a report to the proofs it counts."""
    dirs = tuple(d + '/' for d in re.findall(r'\bfiles\("(Solidity/[\w/]+)"\)', script))
    if not dirs: raise SystemExit('olean_reach: scripts/check-testsuite.sh names no Solidity/ directory; update script_read')
    return [m for m, v in modules.items() if v['path'].startswith(dirs)]


def slice_check(g, live, needed, dead):
    """Module-grain check of a deletion slice; returns (summary, failed)."""
    out, failed = {}, False
    for label, path, want in (('needed', needed, True), ('dead', dead, False)):
        if not path: continue
        names = Path(path).read_text().split()
        absent = [m for m in names if m not in g.modules]
        wrong = sorted(m for m in names if m in g.modules and (m in live) != want)
        lexical = sorted(m for m in names if m in g.modules and m not in g.rows)
        out[label] = dict(modules=len(names), as_expected=len(names) - len(absent) - len(wrong), wrong=wrong,
                          absent=absent, without_olean=lexical)
        failed |= bool(wrong or absent)
    return out, failed


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--base', default='HEAD'); ap.add_argument('--out', type=Path, default=WORK)
    ap.add_argument('--needed'); ap.add_argument('--dead')
    ap.add_argument('--jobs', type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument('--partial', action='store_true', help='accept Solidity/ modules without an .olean (lexical edges)')
    args = ap.parse_args()
    base = subprocess.check_output(['git', '-C', ROOT, 'rev-parse', args.base + '^{commit}'], text=True).strip()
    if subprocess.run(['git', '-C', ROOT, 'diff', '--quiet', base, '--', '*.lean']).returncode:
        raise SystemExit('olean_reach: the working tree differs from --base in .lean files; the build would not match')
    r = load_reach(base)
    started = start_export(args.jobs, (p.read_text() for p in (ROOT / 'Solidity').rglob('*.lean')))
    report, _, nodes, modules, texts, _, lexical = r.build()
    rows = finish_export(started, modules)
    missing = [m for m, v in modules.items() if v['path'].startswith('Solidity/') and m not in rows]
    if missing and not args.partial:
        raise SystemExit('olean_reach: %d Solidity/ modules have no .olean (build them, or --partial): %s'
                         % (len(missing), ' '.join(missing[:5])))
    g = Graph(nodes, modules, texts, lexical, rows)
    report, unreachable, roots = census(r, g, report, nodes, modules, texts)
    seeds, cone = headline_cone(r, g, nodes, modules, texts, lexical)
    # A module with no source node (`export`, `deriving instance`, `run_cmd`) is never judged: it stays.
    unjudged = {g.context[m] for m, v in modules.items() if not g.bymod[m] and not v['generated_reasons']}
    read = {g.context[m] for m in script_read(r.git('show', base + ':scripts/check-testsuite.sh'), modules)}
    closed = g.close(roots | seeds | unjudged | read, whole_modules=True)
    live = {nodes[i]['module'] for i in g.only_nodes(closed)} | {m for m in modules if not g.bymod[m]}
    rest = sorted(m for m in modules if m not in live)
    unused = [m for m in rest if modules[m]['path'].startswith('Solidity/')]
    cone.update(dead_uses=g.uses(unused, set(unused), closed),
                outside_uses=g.uses([m for m in rest if m not in unused], set(unused), closed))
    listing = ''.join(m + '\n' for m in unused)
    cone['dead_modules_sha256'] = hashlib.sha256(listing.encode()).hexdigest()
    args.out.mkdir(parents=True, exist_ok=True)
    for name, data in (('reach.json', report), ('compiled-cone.json', cone)):
        (args.out / name).write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')
    with (args.out / 'unreachable.csv').open('w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=['module', 'decls', 'lines', 'last_touched', 'generated', 'path'], lineterminator='\n')
        w.writeheader(); w.writerows(unreachable)
    result = dict(base=base, unreachable_declarations=sum(x['decls'] for x in unreachable),
                  unreachable_modules=len(unreachable), graph={k: v for k, v in report['graph'].items() if k != 'imports_outside_tracked_source'},
                  cone={k: v for k, v in cone.items() if isinstance(v, dict) and not k.endswith('_uses')})
    (args.out / 'dead-modules.txt').write_text(listing)
    result['dead_modules'] = len(unused)
    checks, failed = slice_check(g, live, args.needed, args.dead)
    print(json.dumps(dict(result, **checks), indent=1))
    return 1 if failed else 0


if __name__ == '__main__': sys.exit(main())
