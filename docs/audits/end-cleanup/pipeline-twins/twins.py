#!/usr/bin/env python3
"""Declarations and modules that differ only by compiler pipeline or dirty-bit cleaning.

Usage (any cwd): twins.py [--rev REV] [--out DIR] [--check]
  --rev REV   measure REV (default: the base recorded in summary.json)
  --out DIR   where to write twins.tsv, rejected.tsv, skipped.tsv and summary.json (default: here)
  --check     compare with the committed files instead of writing them

Lexical, over the source at REV; nothing is elaborated. It reuses the scanner parts of
direction-tools/reachability/reach.py (comment stripping, declaration heads, scopes, goals,
import closure) and the near-file shingles of architecture-tools/near_files.py. A
candidate pair has, once the axis words are stripped from its identifiers, either the same
token stream, the same qualified name, or (same module) the same shape with at most five
other token changes. Each declaration is in at most one pair per axis.
"""
import argparse, bisect, collections as C, csv, difflib, functools, importlib.util, io, itertools, json, re, subprocess, tarfile, zlib
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CUT = 'docs/audits/end-cleanup/outside-B.tsv'


def tool(path, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / 'docs/audits' / path)
    mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
    return mod


reach = tool('direction-tools/reachability/reach.py', 'reach')
near = tool('architecture-tools/near_files.py', 'near')
TOK = re.compile(r"\"(?:\\.|[^\"\\])*\"|[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*|\d+|\S", re.U | re.S)
BREAK = (r'^[ \t]*(?:namespace|section|end|open|variable|attribute|set_option|import)\b|^(?:@\[|#|(?:mutual|omit|include|universe|export|local|scoped|private|protected'
         r'|noncomputable|partial|deriving instance|initialize|elab_rules|macro_rules|unseal|run_\w+%s)(?!\w))')
# A project command (`solc_import …`): the first literal of a `syntax … : command` declaration.
OWN = re.compile(r'^[ \t]*(?:(?:scoped|local)\s+)?(?:syntax|macro|elab)\b[^"\n]*"([a-z]\w*)[^"]*"(?:(?!\n\S)[^`])*?:\s*command\b', re.M)
PIPE = r"[lL]egacy|LEGACY|VIAIR|[vV]ia_?I[rR]|(?<![A-Za-z])(?:ir|via)(?=[A-Z_\d.']|$)|(?:IR|Via)(?![a-z])"
DIRT = r"(?<![A-Za-z])(?:raw|dirty|clean|cleaned|masked|unmasked)(?![a-z])|(?:Raw|Dirty|Clean|Cleaned|Masked|Unmasked)(?![a-z])"
AXES = {'pipeline': re.compile(PIPE), 'dirty': re.compile(DIRT)}
WINDOW = 80  # lines between two unnamed commands that are compared pairwise
NEST, LEX = re.compile(r'/-|-/'), re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
NEARMOD = 0.6  # shingle similarity above which two modules are near copies
NEAR = 0.8   # token similarity below which a pair is only a shared name

# Reviewed by hand: (axis, pattern on `module:name`, value[, pattern on the tokens]); the first match wins.
# RECORDS names the merging record of README.md, REJECT says why a similar pair is no twin.
OPERANDS = r'Yul\.LocalU8(Source|Compare|Expr):(source_pair|compare|add)_'
RECORDS = [
    ('pipeline', r'TryPanicProducer|CallMetadata', 'Artifact'),
    ('pipeline', OPERANDS, 'Operands'),
    ('pipeline', r'RecursiveRefusal\.Statement(Primitive)?:', 'Placeholder'),
    ('pipeline', r'WellFormed:Settings', 'Observed'),
    ('pipeline', r'Tactics\.(SelfPowerData|SliceReferenceCopies|TransientWorldSource|OperatorAliasesImport|SignedNumericImport|SourceUnitsImport|QuantifiedDiamond|LibraryTrySource|CreationTrySource)', 'Imported'),
    ('pipeline', r'Evm\.Memory|EntryReturn|FunctionTypes|KnotStableHoist|EvaluationOrder|AuditRepairs|Hunt\.UncheckedScope', 'Ordered'),
    ('pipeline', r'', 'Pipeline'),
    ('dirty', r'CalldataPackets\.RawBytesN\.Controls', 'Payload'),
]
FIXTURE = 'different programs, fixtures or refuted values, not only the pipeline'
REJECT = [
    ('pipeline', r'SuccessfulExpr\.Assign:@', FIXTURE, 'wrapPower'),
    ('pipeline', r'ModelWidthV2:@', FIXTURE, r'nativeOverflow|nativePower|nativeOne|\. logical'),
    ('pipeline', r'[^d]FrameHeapControls:@', FIXTURE, '# eval decide'),
    ('pipeline', r'Tactics\.EvaluationOrder:@', FIXTURE, r'\( x \+ 1 \) \+ a'),
    ('pipeline', r'Hunt\.EvaluationOrder:memory_read|:aliasIRRequire|:alias34IR', FIXTURE),
    ('pipeline', r'SourceUnitsImport:@', FIXTURE, '"clean"'),
    ('pipeline', r'MemoryStructReferenceDefaultExamples:@', FIXTURE, 'Compiler.compile 0'),
    ('pipeline', r'UnsignedQuotRem\w+Controls:', FIXTURE, r'z[lv](Src|Tgt)'),
    ('pipeline', r'PhysicalObjectControls:@', FIXTURE, r'legacy false|viaIR true|false \. legacy|true \. viaIR'),
    ('pipeline', r'Yul\.Checks\.LocalU8Expr:@', FIXTURE, 'checkedOverflow'),
    ('pipeline', r'AssumptionV2\.Provenance:@', FIXTURE, 'legacyLeft|viaIRRight'),
    ('pipeline', r'P6Residual|P6InputControls:@|ReferenceRegisteredControls:@|WidthCastControls:@|UnsignedCastControls:@|:wrong_alias|WrappedPairControls', FIXTURE),
    ('dirty', r'CalldataPackets\.\w+\.Execution', 'the accepting and the reverting half of one case split'),
    ('dirty', r'CalldataPackets\.RawBytesN\.Controls', None),
    ('dirty', r'CalldataPackets\.Raw\w+\.Controls', 'the dirty payload holds other values or words, not the same value with unclean bits'),
    ('dirty', r'SliceOpen', 'raw or clean has another meaning here'),
    ('dirty', r'SourceCapturedByteCommitControls', 'dirty = leftover storage tail, not unclean high bits'),
    ('dirty', r'SourceStorageCopyPrefixControls', 'raw = optional storage cell against its defaulted read'),
    ('dirty', r'UncheckedNegation|UncheckedQuotRem|Elab\.Total', 'raw = raw expression resolved by the producer'),
    ('dirty', r'OwnershipPlan|OwnedBoolOwnership|RetainedEntryOwnership|Generic\.Plan|InventoryObject', 'raw = physical slots against their decoded snapshot'),
    ('dirty', r'GoalPins|CleanTailFlow|SourceClockTransactions', 'raw or clean has another meaning here'),
    ('dirty', r'FreshMappingHistory|P6SnapshotCopy|CalldataUintCopy|TailGuard', 'a different fixture; no value is cleaned'),
    ('dirty', r'Yul\.(Checks\.)?(LocalBool|RawPureInit|LocalWordView|LocalBlock|Raw|Local)', 'clean = typed source local, raw = word local: two constructors of one LocalValue'),
    ('dirty', r'ScopedRawStatement', 'a different statement'),
]


@functools.lru_cache(None)
def strip(axis, s):
    """`s` without its axis words, case-folded (`arraysIR` and `arrays` agree, as do `irC` and `C`)."""
    out = AXES[axis].sub('', s)
    if out == s: return s.casefold()
    out = re.sub(r'\.{2,}', '.', re.sub(r'_+', '_', out)).strip('._')
    return re.sub(r'(?<=\.)_|_(?=\.)', '', out).casefold()


def restrung(text, ct):
    """`ct` (comments and strings blanked) with its string literals put back."""
    out, i, depth = list(ct), 0, 0
    while x := (NEST if depth else LEX).search(text, i):
        i = x.end()
        if x.group() == '/-': depth += 1
        elif x.group() == '-/': depth -= depth > 0
        elif x.group()[0] == '"': out[x.start():i] = x.group()
    return ''.join(out)


def parse(item):
    path, text, stop = item
    ct = reach.clean(text); table = reach.scopes(ct); full = restrung(text, ct)
    heads = list(reach.DECL.finditer(ct)); cmds = list(reach.COMMAND.finditer(ct))
    # A blanked string before a command reads as blank space, so start at the keyword.
    begin = lambda x: x.end() - len(x.group().lstrip())
    cuts = sorted({len(ct)} | {begin(x) for x in heads + cmds} | {x.start() for x in re.finditer(stop, ct, re.M)})
    module, out = path[:-5].replace('/', '.'), []
    for x in heads + cmds:
        line = text.count('\n', 0, x.start(1) if x.re is reach.DECL else x.end()) + 1
        name = x.group(2) if x.re is reach.DECL else None
        kind = x.group(1) if x.re is reach.DECL else 'command'
        if not name or name in (':', ':='): name = '@%d' % line
        raw = full[begin(x):cuts[bisect.bisect_right(cuts, x.end())]].strip()
        if '#print axioms' in raw: continue  # an axiom pin only follows its theorem
        toks = TOK.findall(raw)
        if name in toks: toks[toks.index(name)] = '□'
        out.append(dict(module=module, name=name, kind=kind, line=line, lines=raw.count('\n') + 1, toks=toks,
                        q=name if name[0] == '@' else reach.qualify(table, x.start(), name)))
    imports = [i for row in reach.IMPORT.findall(ct) for i in row.split() if i != 'all']
    return module, text.count('\n'), imports, out


def sources(rev):
    raw = subprocess.check_output(['git', '-C', str(ROOT), 'archive', rev, '--', 'Solidity'])
    with tarfile.open(fileobj=io.BytesIO(raw)) as tar:
        return {m.name: tar.extractfile(m).read().decode() for m in tar if m.isfile() and m.name.endswith('.lean')}


def residual(axis, a, b):
    """Token changes that are not an axis change, as `x→y`."""
    out = []
    A, B = ([strip(axis, t) for t in n['toks']] for n in (a, b))
    for op, i, j, k, l in difflib.SequenceMatcher(None, A, B, autojunk=False).get_opcodes():
        if op != 'equal': out.append(' '.join(a['toks'][i:j]) + '→' + ' '.join(b['toks'][k:l])); continue
        out += [x + '→' + y for x, y in zip(a['toks'][i:j], b['toks'][k:l])
                if x != y and not AXES[axis].search(x) and not AXES[axis].search(y)]
    return list(dict.fromkeys(out))


def pairs(axis, decls):
    rx, cand = AXES[axis], {}
    marked = [n for n in decls if rx.search(n['q']) or any(rx.search(t) for t in n['toks'])]
    keys = {strip(axis, n['q']) for n in marked if n['name'][0] != '@'}
    names, bodies, shapes = C.defaultdict(list), C.defaultdict(list), C.defaultdict(list)
    for n in decls:
        if n['name'][0] != '@' and strip(axis, n['q']) in keys: names[strip(axis, n['q'])].append(n)
    modules, axial_ids = {n['module'] for n in marked}, {id(n) for n in marked}
    # `T` against `IR := { T with … }`: only one side may carry an axis word.
    for n in decls if axis == 'pipeline' else marked:
        if n['module'] not in modules or len(n['toks']) < 4: continue
        if id(n) in axial_ids: bodies[tuple(strip(axis, t) for t in n['toks'])].append(n)
        shapes[(n['module'],) + tuple('i' if t[0].isalnum() else t[0] for t in n['toks'])].append(n)
    def add(a, b):
        if a is b or a['toks'] == b['toks'] and strip(axis, a['q']) != strip(axis, b['q']): return
        if a['q'] == b['q'] and a['name'][0] != '@' or a['module'] == b['module'] and a['line'] == b['line']: return
        cand[tuple(sorted((id(a), id(b))))] = (a, b)
    for group in itertools.chain(names.values(), bodies.values()):
        if 1 < len(group) <= 60:
            for a, b in itertools.combinations(group, 2): add(a, b)
    for group in shapes.values():
        for a, b in itertools.combinations(group, 2):
            holes = {(x, y) for x, y in zip(a['toks'], b['toks']) if x != y}
            axial = {(x, y) for x, y in holes if strip(axis, x) == strip(axis, y) and (rx.search(x) or rx.search(y))}
            oneside = axis == 'pipeline' and len(holes) == 1 and any(rx.search(t) and not strip(axis, t) for hole in holes for t in hole)
            if (axial or oneside) and len(holes - axial) <= 5: add(a, b)
    # Unnamed commands a few lines apart may gain or lose tokens, so shapes miss them.
    unnamed = C.defaultdict(list)
    for n in marked if axis == 'pipeline' else ():
        if n['name'][0] == '@': unnamed[n['module']].append((n, sum(bool(rx.search(re.sub('[lL]egacy|LEGACY', '', t))) for t in n['toks'])))
    for group in unnamed.values():
        for (a, x), (b, y) in itertools.combinations(group, 2):
            if abs(a['line'] - b['line']) > WINDOW or x == y: continue
            m = difflib.SequenceMatcher(None, *([strip(axis, t) for t in n['toks']] for n in (a, b)), autojunk=False)
            if m.real_quick_ratio() >= NEAR and m.quick_ratio() >= NEAR and m.ratio() >= NEAR: add(a, b)
    scored = []
    for a, b in cand.values():
        A, B = ([strip(axis, t) for t in n['toks']] for n in (a, b))
        score = difflib.SequenceMatcher(None, A, B, autojunk=False).ratio()
        same = strip(axis, a['q']) == strip(axis, b['q']) and a['name'][0] != '@'
        scored.append((bool(family(REJECT, axis, a, b)), not same, a['module'] != b['module'], -score, abs(a['line'] - b['line']), a['module'], a['line'], b['module'], b['line'], a, b))
    used, out = set(), []
    for row in sorted(scored, key=lambda r: r[:9]):
        a, b = row[9:]
        if id(a) in used or id(b) in used: continue
        used |= {id(a), id(b)}
        if (b['module'], b['line']) < (a['module'], a['line']): a, b = b, a
        out.append((-row[3], a, b))
    return out


def measure(rev):
    text = sources(rev)
    own = {w for t in text.values() if 'command' in t for w in OWN.findall(t)}
    stop = BREAK % ''.join('|' + w for w in sorted(own))
    with Pool() as pool: parsed = pool.map(parse, [(p, t, stop) for p, t in sorted(text.items())], chunksize=40)
    size = {m: n for m, n, _, _ in parsed}
    decls = [d for *_, ds in parsed for d in ds]
    homes, bymod = C.defaultdict(list), C.defaultdict(list)
    for i, d in enumerate(decls): homes[d['q']].append((d['module'], i)); bymod[d['module']].append(i)
    sol = {m: dict(imports=imps, nl=n) for m, n, imps, _ in parsed}
    goals = reach.goals(text, {p: p[:-5].replace('/', '.') for p in text})
    outside = reach.cone_variant('B', sol, decls, C.defaultdict(tuple), bymod, goals, homes, frozenset(), ())[1]
    cone = set(sol) - set(outside)
    return text, size, decls, cone


def cutlist():
    rows = csv.DictReader(io.StringIO((ROOT / CUT).read_text()), delimiter='\t')
    names = [r['module_or_subtree'] for r in rows]
    exact, trees = {n for n in names if n[-1] != '*'}, tuple(n[:-1] for n in names if n[-1] == '*')
    return lambda m: m in exact or m.startswith(trees)


def family(table, axis, a, b):
    for ax, pattern, value, *text in table:
        if ax == axis and any(re.search(pattern, n['module'] + ':' + n['name']) and all(re.search(t, ' '.join(n['toks'])) for t in text) for n in (a, b)): return value
    return None


def shingle(item):
    """A module's axis words and its alpha-renamed 10-token shingles, hashed the same way in every run."""
    path, text = item
    toks = near.canon(text)
    words = {axis: sorted(rx.findall(reach.clean(text))) for axis, rx in AXES.items()}
    return path[:-5].replace('/', '.'), words, {zlib.crc32(' '.join(toks[i:i + 10]).encode()) for i in range(len(toks) - 9)} if len(toks) >= 300 else set()


def modulepairs(text):
    """Near copies among all modules, whatever their names, and how many differ in their axis words."""
    with Pool() as pool: rows = pool.map(shingle, sorted(text.items()), chunksize=40)
    index, shared, sets = C.defaultdict(list), C.Counter(), {m: sh for m, _, sh in rows if sh}
    words = {m: w for m, w, _ in rows}
    for m, sh in sets.items():
        for h in sh:
            if h % 16 == 0: index[h].append(m)
    for ms in index.values():
        if 1 < len(ms) <= 60: shared.update(itertools.combinations(ms, 2))
    out = []
    for (a, b), n in shared.items():
        if n < 3 or min(len(sets[a]), len(sets[b])) / max(len(sets[a]), len(sets[b])) < NEARMOD: continue
        score = len(sets[a] & sets[b]) / len(sets[a] | sets[b])
        if score >= NEARMOD: out.append((round(score, 2), a, b, [axis for axis in AXES if words[a][axis] != words[b][axis]]))
    return sorted(out, key=lambda r: (-r[0], r[1:]))


def render(rev, before):
    text, size, decls, cone = measure(rev)
    listed = cutlist()
    old_size, old = measure(before)[1:3]
    gone = {m for m in old_size if m not in size}
    twins, rejected, total = [], [], C.defaultdict(C.Counter)
    for axis in AXES:
        for score, a, b in pairs(axis, decls):
            rest = residual(axis, a, b)
            reason = family(REJECT, axis, a, b) or ('only the name matches' if score < NEAR else None)
            state = 'cone' if {a['module'], b['module']} & cone else 'cut-listed' if listed(a['module']) and listed(b['module']) else 'outside'
            row = [axis, state, a['module'], a['name'], a['line'], a['lines'], b['module'], b['name'], b['line'], b['lines'], '%.2f' % score]
            if reason: rejected.append(row + [reason]); continue
            what = 'exact' if not rest else 'near'
            record = family(RECORDS, axis, a, b) or 'UNASSIGNED'
            if record == 'Pipeline' and rest: record = 'Observed'
            twins.append(row + [what, record, '; '.join(rest)])
            t = total[axis + '/' + state + '/' + what]
            t['pairs'] += 1; t['lines'] += a['lines'] + b['lines']; t['smaller_side_lines'] += min(a['lines'], b['lines'])
    head = 'axis state module_a decl_a line_a lines_a module_b decl_b line_b lines_b similarity'.split()
    order = lambda r: (r[0], r[1], r[2], r[4])
    def tsv(cols, rows):
        out = io.StringIO(); w = csv.writer(out, delimiter='\t', lineterminator='\n'); w.writerow(head + cols); w.writerows(sorted(rows, key=order)); return out.getvalue()
    mods = modulepairs(text)
    records = C.defaultdict(C.Counter)
    for r in twins:
        c = records[r[12]]; c['pairs'] += 1; c['cone_pairs'] += r[1] == 'cone'; c['lines'] += r[5] + r[9]; c['smaller_side_lines'] += min(r[5], r[9])
    skipped = []
    for axis in AXES:
        for score, a, b in pairs(axis, old):
            if {a['module'], b['module']} & gone and score >= NEAR and not family(REJECT, axis, a, b):
                state = 'cut' if all(listed(m) for m in {a['module'], b['module']} & gone) else 'removed'
                skipped.append([axis, state, a['module'], a['name'], a['line'], a['lines'], b['module'], b['name'], b['line'], b['lines'], '%.2f' % score])
    cut = {m for m in gone if listed(m)}
    summary = dict(base=rev, before=before, removed_since=dict(modules=len(gone), lines=sum(old_size[m] for m in gone), cut_listed_modules=len(cut),
                   cut_listed_lines=sum(old_size[m] for m in cut), cut_listed_still_present=sum(map(listed, size)), pairs=len(skipped)), modules=len(size), lines=sum(size.values()), cone_modules=len(cone), declarations=len(decls),
                   totals={k: dict(v) for k, v in sorted(total.items())}, records={k: dict(v) for k, v in sorted(records.items())},
                   rejected=dict(sorted(C.Counter(r[0] + ': ' + r[11] for r in rejected).items())),
                   near_module_pairs=len(mods), near_module_pairs_with_other_axis_words=[m for m in mods if m[3]])
    return {'twins.tsv': tsv(['kind', 'record', 'other_changes'], twins), 'rejected.tsv': tsv(['reason'], rejected), 'skipped.tsv': tsv([], skipped),
            'summary.json': json.dumps(summary, indent=1, ensure_ascii=False) + '\n'}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--rev'); ap.add_argument('--out', type=Path, default=HERE); ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    rev = args.rev or json.loads((HERE / 'summary.json').read_text())['base']
    rev = subprocess.check_output(['git', '-C', str(ROOT), 'rev-parse', rev + '^{commit}'], text=True).strip()
    before = json.loads((HERE.parent / 'cone.json').read_text())['base']
    if subprocess.run(['git', '-C', str(ROOT), 'cat-file', '-e', before], stderr=subprocess.DEVNULL).returncode:
        raise SystemExit('missing the cut base: git fetch --depth=1 origin ' + before)
    args.out.mkdir(parents=True, exist_ok=True)
    for name, content in render(rev, before).items():
        if args.check:
            if (args.out / name).read_text() != content: raise SystemExit('stale ' + name)
        else: (args.out / name).write_text(content)
    print(('PASS twins at ' if args.check else 'WROTE twins at ') + rev)


if __name__ == '__main__': main()
