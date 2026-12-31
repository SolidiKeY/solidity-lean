#!/usr/bin/env python3
"""fragments.py [--check | --resolve [--lane NAME] [--ours-lane NAME] | --force]

The shared bookkeeping files every lane appends to are generated from
per-lane fragments (`docs/parallelism.md`, "Shared registries"):

  combined file                   fragments
  docs/module-map.md              docs/module-map.d/*.md
  docs/module-map/<area>.md       docs/module-map/<area>.d/*.md
  docs/README.md                  docs/README.d/**/*.md
  TERRA-TODO.md                   TERRA-TODO.d/*.md
  scripts/g07-axiom-pins.json     seeded legacy fragments + neutral scripts/axiom-pins/<sha256>.json
                                  (local Git-ignored copy; the fragments are the record)

Area maps project module labels and source links into indexes of canonical
fragments. Other Markdown files concatenate their fragments, ordered by
path component (bytewise: `00-base.md` first, lane names next, `~tail.md`
last; a subdirectory is a slot sorted by its name).  The pins inventory is the
union of its fragments, one per Lean file (the file's pins, its keys
`<file>.lean:<name>`), sorted and printed as `check-axiom-pins.mjs --write`
orders it; JSON has no comments, so it carries no marker.  It is not
tracked: the write refreshes the local copy, `--check` validates the fragments
and never reads that copy, and both refuse a tree that still tracks it.

  fragments.sh            rewrite every combined file that differs; refuse
                          (exit 1) when a combined file holds lines no
                          fragment here or at HEAD produced (a direct edit)
                          unless --force drops them
  fragments.sh --check    write nothing; exit 1 listing stale combined files
  fragments.sh --resolve  after a merge (MERGE_HEAD, or HEAD a merge commit):
                          move each side's direct edits of a combined file
                          into fragments (the side's lane name), regenerate
                          the combined files and the library roots, stage
                          them; exit 1 if other conflicts remain.  A side that
                          still tracks the pin inventory (a modify/delete
                          conflict) has its pins moved into fragments and the
                          file stays deleted

Exit 0 = up to date (or rewritten / resolved), 1 = stale, refused or
conflicts left, 2 = invalid input or another error.
"""
import difflib, importlib.util, json, os, pathlib, posixpath, re, subprocess, sys
from urllib.parse import quote

FIXED = [("docs/module-map.md", "docs/module-map.d", "md"),
         ("docs/README.md", "docs/README.d", "md"),
         ("TERRA-TODO.md", "TERRA-TODO.d", "md")]
# Untracked: generated from the pin fragments; only a merge side can still track it.
PINS = "scripts/g07-axiom-pins.json"
PIN_HELPER = pathlib.Path(__file__).resolve().parents[1] / "check-axiom-pins.mjs"
DOC_INDEX = "docs/document-index.md"
PIN_FRAGMENT_ROOTS = ("scripts/g07-axiom-pins.d", "scripts/axiom-pins")
AREAS = "docs/module-map"
# Every file register.sh writes; one missing here stays conflicted after `--resolve`.
ROOTS = ["Solidity.lean", "SolidityExamples.lean", "Bridge/SolidityBridge.lean",
         "Solidity/Goals.lean", "SoliditySlowExamples.lean", "SolidityControls.lean",
         "SolidityVerifier.lean", "SolidityVerifierExamples.lean", "SolidityVerifierControls.lean",
         "SolidityCompiler.lean", "SolidityCompilerExamples.lean", "SolidityCompilerControls.lean",
         "Solidity/Examples/Goals/VerifierPackageIndependent.lean",
         "Solidity/Controls/ImportFingerprint.lean"]
JS = r"""let s="";process.stdin.setEncoding("utf8");process.stdin.on("data",c=>s+=c).on("end",()=>{
const {dicts,compact}=JSON.parse(s),o={};for(const [p,d] of Object.entries(dicts)){
o[p]=JSON.stringify(Object.fromEntries(Object.entries(d).sort(([a],[b])=>a.localeCompare(b))),null,compact?undefined:1)+"\n";}
process.stdout.write(JSON.stringify(o));});"""


# Share the navigation checker's definition of clickable (rather than example) links.
_navigation_spec = importlib.util.spec_from_file_location(
    "doc_navigation", pathlib.Path(__file__).resolve().parents[1] / "check-doc-navigation.py")
_navigation = importlib.util.module_from_spec(_navigation_spec)
_navigation_spec.loader.exec_module(_navigation)


class Error(Exception): pass


def git(*a, check=True, inp=None):
    r = subprocess.run(["git", *a], capture_output=True, input=inp)
    if check and r.returncode: raise Error(f"git {' '.join(a)}: {r.stderr.decode()[-300:]}")
    return r.stdout


def marker(d):
    return f"<!-- Generated from {d}/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->\n"


def unmark(text, d):
    m = marker(d)
    return text[len(m):] if text.startswith(m) else text


def canon(dicts, compact=False):
    """{path: dict} -> {path: canonical JSON text}, sorted as check-axiom-pins.mjs sorts."""
    if not dicts: return {}
    r = subprocess.run(["node", "-e", JS], input=json.dumps({"dicts": dicts, "compact": compact}).encode(), capture_output=True)
    if r.returncode: raise Error("node: " + r.stderr.decode()[-300:])
    return json.loads(r.stdout)


def unique_json(raw):
    def pairs(items):
        obj = {}
        for key, value in items:
            if key in obj: raise ValueError(f"duplicate key: {key}")
            obj[key] = value
        return obj
    return json.loads(raw, object_pairs_hook=pairs)


def fragment_op(t, operation="validate", desired=None, objects=None):
    request = {"op": operation, "root": os.getcwd(), "revision": t.rev}
    if t.rev is not None:
        entries = git("ls-tree", "-r", "-z", t.rev, "--", *PIN_FRAGMENT_ROOTS).decode().split("\0")
        for entry in filter(None, entries):
            metadata, path = entry.split("\t", 1)
            if metadata.split()[0] not in ("100644", "100755"):
                raise Error(f"unexpected nonregular fragment path: {path}")
        fs = sorted(f for d in PIN_FRAGMENT_ROOTS for f in t.under(d))
        t.prefetch(fs)
        request["files"] = {f: t.read(f) for f in fs}
    if desired is not None: request["desired"] = desired
    if objects is not None: request["objects"] = objects
    r = subprocess.run(["node", str(PIN_HELPER), "--fragment-op"],
                       input=json.dumps(request).encode(), capture_output=True)
    if r.returncode: raise Error(r.stderr.decode().strip())
    return json.loads(r.stdout)


class Tree:
    """The working tree (rev None) or a commit's tree."""
    def __init__(self, rev=None):
        self.rev = rev; self.cache = {}
        if rev is None:
            out = git("ls-files", "-co", "--exclude-standard", "-z").decode().split("\0")
            self.files = {f for f in out if f and os.path.isfile(f)}
        else:
            out = git("ls-tree", "-r", "-z", "--name-only", rev).decode().split("\0")
            self.files = {f for f in out if f}

    def has_dir(self, d): return any(f.startswith(d + "/") for f in self.files)

    def under(self, d): return [f for f in self.files if f.startswith(d + "/")]

    def read(self, p):
        if p not in self.files: return None
        if p not in self.cache:
            if self.rev is None: self.cache[p] = pathlib.Path(p).read_bytes().decode()
            else: self.prefetch([p])
        return self.cache[p]

    def prefetch(self, paths):
        if self.rev is None: return
        want = [p for p in paths if p in self.files and p not in self.cache]
        if not want: return
        out = git("cat-file", "--batch", inp="".join(f"{self.rev}:{p}\n" for p in want).encode())
        i = 0
        for p in want:
            nl = out.index(b"\n", i); size = int(out[i:nl].split()[2])
            self.cache[p] = out[nl + 1:nl + 1 + size].decode(); i = nl + 1 + size + 1


def specs(t):
    out = [(c, d, k) for c, d, k in FIXED if t.has_dir(d)]
    areas = sorted({f.split("/")[2] for f in t.files if f.startswith(AREAS + "/") and f.count("/") >= 3})
    out += [(f"{AREAS}/{a[:-2]}.md", f"{AREAS}/{a}", "md") for a in areas if a.endswith(".d")]
    return out


def ordered(t, d, kind, errors):
    ext = ".md" if kind == "md" else ".json"
    fs = t.under(d)
    for f in fs:
        if not f.endswith(ext): errors.append(f"{f}: not a {ext} fragment")
    return sorted((f for f in fs if f.endswith(ext)), key=lambda f: tuple(f[len(d) + 1:].split("/")))


def json_parts(t, d, errors):
    """Validated union; placement/seed/duplicate rules are shared with the writer."""
    try: return fragment_op(t)["parts"]
    except Error as e: errors.append(str(e)); return {}


AREA_INDEX = "Canonical descriptions and source links are in the linked fragments.\n"
FRAGMENT_RELATIVE_LINKS = "<!-- fragment-relative-links -->"


def rebase_source_link(link, fragment, area):
    """Project an explicit ./ or ../ URL while retaining its query, anchor and label."""
    match = re.search(r"\]\((\.\.?/[^\s<>()?#]+)(?=[\s?#)])", link)
    if match is None:
        return link
    destination = posixpath.join(posixpath.dirname(fragment), match[1])
    target = posixpath.relpath(destination, posixpath.dirname(area))
    return link[:match.start(1)] + target + link[match.end(1):]


def area_directory(d):
    return d.startswith(AREAS + "/") and d.count("/") == 2 and d.endswith(".d")


def area_index(c, fragments):
    """Project only row labels; canonical prose stays in the linked input files."""
    title = pathlib.PurePosixPath(c).stem.replace("-", " ")
    out = [f"# {title} module index\n\n", AREA_INDEX,
           "\n| Modules | Canonical fragment | Sources |\n|---|---|---|\n"]
    for path, text in fragments:
        target = quote(posixpath.relpath(path, posixpath.dirname(c)), safe="/")
        label = pathlib.PurePosixPath(path).name
        labels = []
        sources = _navigation.source_links(text)
        fragment_relative = text.startswith(FRAGMENT_RELATIVE_LINKS + "\n")
        for line in text.splitlines():
            cell = line.split("|", 2)[1].strip() if line.startswith("|") else ""
            if "`" in cell:
                # Linked module labels already include their own source URLs.
                for link in _navigation.source_links(cell):
                    if link in sources:
                        sources.remove(link)
                    if fragment_relative:
                        cell = cell.replace(link, rebase_source_link(link, path, c))
                labels.append(cell)
        # Keep the historical aggregate-relative convention unless a fragment opts in.
        if fragment_relative:
            sources = [rebase_source_link(link, path, c) for link in sources]
        for index, cell in enumerate(labels or ["—"]):
            links = " ".join(sources) if index == 0 else ""
            out.append(f"| {cell} | [{label}]({target}) | {links} |\n")
    return "".join(out)


def generate(t, c, d, kind, errors, project=True):
    if kind == "md":
        fs = ordered(t, d, "md", errors); t.prefetch(fs); parts = []
        for f in fs:
            s = t.read(f)
            if s and not s.endswith("\n"): errors.append(f"{f}: does not end with a newline")
            parts.append(s)
        return marker(d) + (area_index(c, zip(fs, parts)) if project and area_directory(d) else "".join(parts))
    merged = {}
    for obj in json_parts(t, d, errors).values(): merged.update(obj)
    return canon({"x": merged}, compact=True)["x"]


def lines(s): return s.splitlines(keepends=True)


def direct_md(cur, gen_now, gen_head):
    """Lines of cur that neither the current fragments nor HEAD's produce."""
    a, b = lines(gen_now), lines(cur); known = set(lines(gen_head))
    out = []
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if tag in ("insert", "replace"): out += [l for l in b[j1:j2] if l.strip() and l not in known]
    return out


def has_pins(t): return any(t.has_dir(d) for d in PIN_FRAGMENT_ROOTS)


def tracked_pins():
    """Whether the index still holds the combined pin inventory (a conflict stage counts)."""
    return bool(git("ls-files", "-z", "--", PINS))


def pin_text(w, head, errors):
    """The pin inventory's text, or None in a tree without the pin checker; absent fragments are an error."""
    if not (has_pins(w) or tracked_pins() or (head and has_pins(head)) or "scripts/check-axiom-pins.mjs" in w.files): return None
    if not has_pins(w): errors.append(f"no pin fragments under {' or '.join(PIN_FRAGMENT_ROOTS)}"); return None
    return generate(w, PINS, PIN_FRAGMENT_ROOTS[0], "json", errors)


def merge_only_pins(sides, merged):
    """Pins the merge result's own combined file (index/worktree, or HEAD) holds and no side or fragment does."""
    texts = [Tree("HEAD").read(PINS)]
    if tracked_pins() and os.path.isfile(PINS): texts.append(pathlib.Path(PINS).read_text())
    known = [unique_json(t.read(PINS) or "{}") for t in sides] + [merged]
    lost = []
    for text in filter(None, texts):
        if re.search(r"^<<<<<<< ", text, re.M): continue  # an unedited textual conflict of the two sides
        try: have = unique_json(text)
        except ValueError as e: raise Error(f"invalid combined pin inventory in the merge result: {e}")
        if not isinstance(have, dict): raise Error("the merge result's combined pin inventory is not an object")
        lost += [k for k, v in have.items() if k not in lost and not any(d.get(k) == v for d in known)]
    return lost


def refuse_tracked_pins(want):
    print(f"{PINS}: still tracked, but it is generated from its fragments; run --resolve after a merge, "
          "else record its pins in the fragments and remove it with `git rm`")
    try: have = unique_json(pathlib.Path(PINS).read_text())
    except (OSError, ValueError): have = None
    if not isinstance(have, dict): return
    extra = [k for k, v in have.items() if want.get(k) != v]
    if extra: print(f"{PINS}: {len(extra)} pin(s) differ from the fragments:")
    for k in extra[:10]: print("  " + k[:160])


def write_mode(check, force):
    w = Tree(); errors = []; stale = 0; refused = 0
    head = Tree("HEAD") if git("rev-parse", "-q", "--verify", "HEAD", check=False) else None
    sp = specs(w)
    have = {c for c, _, _ in sp}
    for f in sorted(w.files):
        if f.startswith(AREAS + "/") and f.count("/") == 2 and f.endswith(".md") and f not in have:
            errors.append(f"{f}: an area file without fragments; move it to {f[:-3]}.d/<lane>.md")
    out = {}
    pins = pin_text(w, head, errors)
    if pins is not None and not errors:
        if tracked_pins(): refused = 1; refuse_tracked_pins(json.loads(pins))
        elif not check: out[PINS] = pins  # a local copy is never read, only replaced
    for c, d, kind in sp:
        want = generate(w, c, d, kind, errors); have_text = w.read(c)
        if have_text == want: continue
        stale = 1
        if check:
            if have_text is None: print(f"{c}: missing (fragments in {d}/)")
            else:
                diff = list(difflib.unified_diff(lines(have_text), lines(want), c, f"{c} (from {d}/)", n=0))
                print(f"{c}: differs from its fragments in {d}/ ({sum(1 for l in diff if l[:1] in '+-') - 2} lines)")
                for l in diff[2:14]: print("  " + l.rstrip("\n")[:160])
            continue
        if have_text is not None and not force and head is not None and head.has_dir(d):
            hgen = generate(head, c, d, kind, [])
            if area_directory(d):
                hgen += generate(head, c, d, kind, [], project=False)
            # stale output: lines the fragments produced when c was last written are not direct edits
            for rev in git("log", "-n", "3", "--format=%H", "HEAD", "--", c, check=False).decode().split():
                hgen += generate(Tree(rev), c, d, kind, [])
                if area_directory(d):
                    hgen += generate(Tree(rev), c, d, kind, [], project=False)
            extra = direct_md(unmark(have_text, d), unmark(want, d), unmark(hgen, d))
            if extra:
                refused = 1
                print(f"{c}: {len(extra)} line(s) no fragment produces (a direct edit or a union merge); "
                      f"move them into a fragment under {d}/, run --resolve after a merge, or --force to drop them:")
                for l in extra[:10]: print("  " + l.rstrip("\n")[:160])
                continue
        out[c] = want
    if errors:
        for e in errors: print("fragments: " + e, file=sys.stderr)
        return 2
    if os.path.islink(PINS) and PINS in out: os.remove(PINS)  # replace the local copy, not its target
    for c, s in out.items(): pathlib.Path(c).parent.mkdir(parents=True, exist_ok=True); pathlib.Path(c).write_bytes(s.encode())
    if check and stale: print("fragments: stale combined files; run scripts/coord-tools/fragments.sh", file=sys.stderr)
    return 1 if (check and stale) or refused else 0


def lane_name(s, fallback):
    s = re.sub(r"[^a-z0-9-]+", "-", (s or "").lower()).strip("-")
    if not s: s = fallback
    return s if s[:1].isalpha() else "lane-" + s


def merge_label(text):
    m = re.match(r"Merge (?:branch |remote-tracking branch |commit |ref |tag )?'?([^'\s]+)'?", text or "")
    return m.group(1).rstrip("/").split("/")[-1] if m else None


def resolve(lane, ours_lane):
    gd = pathlib.Path(git("rev-parse", "--git-dir").decode().strip())
    if (gd / "MERGE_HEAD").exists():
        ours = git("rev-parse", "HEAD").decode().strip()
        mh = (gd / "MERGE_HEAD").read_text().split()
        if len(mh) != 1: raise Error("--resolve handles a two-parent merge, not an octopus merge")
        theirs = mh[0]
        msg = (gd / "MERGE_MSG").read_text() if (gd / "MERGE_MSG").exists() else ""
    else:
        ps = git("rev-list", "--parents", "-n1", "HEAD").decode().split()
        if len(ps) != 3:
            raise Error("--resolve needs a two-parent merge in progress or merge commit at HEAD; "
                        "after a rebase or fast-forward run fragments.sh and move refused lines into a fragment")
        ours, theirs = ps[1], ps[2]; msg = git("log", "-1", "--format=%s", "HEAD").decode()
    base = git("merge-base", ours, theirs, check=False).decode().split()
    if not base: raise Error("no merge base")
    lane = lane_name(lane or merge_label(msg), "lane-" + theirs[:8])
    branch = git("symbolic-ref", "-q", "--short", "HEAD", check=False).decode().strip()
    ours_lane = lane_name(ours_lane or branch.rstrip("/").split("/")[-1], "ours-" + ours[:8])
    unmerged = set(git("diff", "--name-only", "--diff-filter=U", "-z").decode().split("\0")) - {""}
    w = Tree(); sides = [(Tree(ours), ours_lane), (Tree(theirs), lane)]; tb = Tree(base[0])
    # Validate all JSON sides before adopting any side's direct edits.
    for t in [w, tb, *(t for t, _ in sides)]:
        conflicted = t.rev is None and any(u.startswith(prefix + "/") for u in unmerged for prefix in PIN_FRAGMENT_ROOTS)
        if not conflicted and any(t.has_dir(prefix) for prefix in PIN_FRAGMENT_ROOTS): fragment_op(t)
        raw = None if t.rev is None else t.read(PINS)  # the worktree copy may be stale or conflicted
        if raw is not None:
            try: obj = unique_json(raw)
            except ValueError as e: raise Error(f"invalid combined pin inventory: {e}")
            fragment_op(t, "objects", objects=[obj])
    resolved, notes, left = set(), [], set()
    sp = specs(w); have = {c for c, _, _ in sp}
    # an area file a side created without fragments becomes that side's fragment
    for f in sorted(w.files | unmerged):
        if f.startswith(AREAS + "/") and f.count("/") == 2 and f.endswith(".md") and f not in have:
            if f in unmerged: notes.append(f"{f}: new area file conflicted; left"); continue
            owner = next((n for t, n in sides if f in t.files and f not in tb.files), lane)
            dst = f"{f[:-3]}.d/{owner}.md"; pathlib.Path(dst).parent.mkdir(parents=True, exist_ok=True)
            pathlib.Path(dst).write_bytes(pathlib.Path(f).read_bytes()); notes.append(f"{f}: moved into {dst}")
            sp.append((f, f[:-3] + ".d", "md")); w = Tree()
    if any(has_pins(t) or (t.rev is not None and PINS in t.files) for t in [w, tb, *(t for t, _ in sides)]):
        sp.append((PINS, PIN_FRAGMENT_ROOTS[0], "json"))
    for c, d, kind in sp:
        if any(u.startswith(prefix + "/") for u in unmerged for prefix in (PIN_FRAGMENT_ROOTS if kind == "json" else (d,))):
            notes.append(f"{c}: a fragment under {d}/ is conflicted; left"); left.add(c); continue
        ok = True
        for t, name in sides:
            comb = t.read(c)
            if comb is None: continue
            own = any(t.has_dir(prefix) for prefix in (PIN_FRAGMENT_ROOTS if kind == "json" else (d,)))
            side_errors = []
            if own: gen = generate(t, c, d, kind, side_errors, project=not (area_directory(d) and AREA_INDEX not in comb))
            elif any(tb.has_dir(prefix) for prefix in (PIN_FRAGMENT_ROOTS if kind == "json" else (d,))):
                gen = generate(tb, c, d, kind, side_errors, project=not (area_directory(d) and AREA_INDEX not in comb))
            else: gen = tb.read(c) or ("{}\n" if kind == "json" else "")
            if side_errors:
                notes.extend(side_errors); ok = False; break
            w = Tree()
            if kind == "md":
                known = set()
                if own and area_directory(d):
                    # Projection rows are derived lines, not new canonical prose.
                    # A side may have committed stale output before the merge.
                    revisions = [t.rev] + git("log", "-n", "3", "--format=%H", t.rev,
                                               "--", c, check=False).decode().split()
                    for rev in revisions:
                        prior = Tree(rev)
                        for project in (False, True):
                            known.update(lines(generate(prior, c, d, kind, [], project=project)))
                ok &= apply_md(w, c, d, unmark(gen, d), unmark(comb, d), name, notes, own, known)
            else:
                ok &= apply_json(w, c, d, unmark(gen, d), unmark(comb, d), name, notes, own,
                                 fragment_op(tb)["merged"] if has_pins(tb) else unique_json(tb.read(c) or "{}"))
        if not ok: left.add(c); continue
        errors = []; w = Tree(); text = generate(w, c, d, kind, errors)
        if errors: notes += errors; left.add(c); continue
        if kind == "json":
            lost = merge_only_pins([t for t, _ in sides], json.loads(text))
            if lost:
                notes.append(f"{c}: {len(lost)} pin(s) only in the merge result; record them in fragments first: " + ", ".join(lost[:3]))
                left.add(c); continue
            # Both sides' pins are in the fragments now: the combined file stays deleted.
            git("rm", "-q", "-f", "--cached", "--ignore-unmatch", "--", c)
            pathlib.Path(c).unlink(missing_ok=True)
            # A root can become empty during adoption but still have index deletions.
            stage = [p for p in PIN_FRAGMENT_ROOTS if w.has_dir(p) or git("ls-files", "-z", "--", p)]
        else: pathlib.Path(c).write_bytes(text.encode()); stage = [c, d]
        if stage: git("add", "-A", "--", *stage)
        resolved.add(c)
    if any(r in unmerged for r in ROOTS) or os.path.isfile("scripts/coord-tools/register.sh"):
        r = subprocess.run(["bash", "scripts/coord-tools/register.sh"], capture_output=True, text=True)
        if r.returncode:
            notes.append("register.sh: " + (r.stdout + r.stderr)[-300:]); left |= {x for x in ROOTS if x in unmerged} or {"register.sh"}
        else:
            # register.sh rewrites one block of the inventory file and skips roots in a sparse
            # checkout: never stage a file that still holds conflict markers.
            done = [x for x in ROOTS if not (os.path.isfile(x) and re.search(
                r"^(?:<<<<<<<|>>>>>>>)", pathlib.Path(x).read_text(errors="replace"), re.M))]
            for x in done:
                if os.path.isfile(x): git("add", "--", x)
            resolved |= {x for x in done if x in unmerged}
    if DOC_INDEX in unmerged:
        # Generated catalog: rebuild it from the merged tree instead of merging two catalogs.
        r = subprocess.run([sys.executable, "scripts/check-doc-navigation.py", "--write"], capture_output=True, text=True)
        if r.returncode: notes.append("check-doc-navigation.py: " + (r.stdout + r.stderr)[-300:]); left.add(DOC_INDEX)
        else: git("add", "--", DOC_INDEX); resolved.add(DOC_INDEX)
    for n in notes: print("fragments: " + n)
    rest = sorted((unmerged - resolved) | left)
    for p in rest: print(f"fragments: still conflicted or not regenerated: {p}")
    print(f"fragments: resolved {len(resolved)} file(s) (lanes {ours_lane}, {lane}); {len(rest)} left")
    return 1 if rest else 0


def frag_lines(w, d):
    """[(path, lines)] of a Markdown fragment directory, in order."""
    return [(f, lines(w.read(f))) for f in ordered(w, d, "md", [])]


def apply_md(w, c, d, gen, comb, name, notes, own, known=()):
    """Move the lines `comb` adds to or drops from `gen` into the working fragments.

    For a side with its own fragments (`own`), its fragments are the truth: its combined
    file may be stale (not regenerated, or union-merged), so only lines no merged fragment
    has are adopted, and nothing is deleted.  For an old-style side every difference is a
    direct edit: a replaced block found once in one fragment is edited there in place,
    a deleted line found once is removed, and an inserted run goes to `<slot>/<lane>.md`.
    """
    a, b = lines(gen), lines(comb)
    frags = frag_lines(w, d); flat = [(f, i, l) for f, ls in frags for i, l in enumerate(ls)]
    present = {l for _, _, l in flat} | set(known)
    dels, repl, adds = set(), {}, []
    def unique(l):
        hits = [(f, i) for f, i, x in flat if x == l]
        if len(hits) > 1: notes.append(f"{c}: {name} changed a line found {len(hits)} times; kept: {l.strip()[:80]}")
        return hits[0] if len(hits) == 1 else None
    def slot_of(i1):
        slot = d
        if i1 > 0:
            anchor = a[i1 - 1]; k = a[:i1 - 1].count(anchor)
            hits = [(f, i) for f, i, x in flat if x == anchor]
            if hits:
                f, i = hits[min(k, len(hits) - 1)]; slot = os.path.dirname(f)
                names = [g for g, _ in frags]; nxt = names.index(f) + 1
                if i == len(dict(frags)[f]) - 1 and nxt < len(names) and os.path.dirname(names[nxt]).startswith(slot + "/"):
                    slot = os.path.dirname(names[nxt])
        return slot
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if tag == "equal": continue
        old, run = a[i1:i2], b[j1:j2]
        if own:
            run = [l for l in run if l.strip() and l not in present]
            if run: adds.append((f"{slot_of(i1)}/{name}.md", run))
            continue
        hits = [unique(l) if l.strip() else None for l in old]
        if tag == "replace" and all(h for h, l in zip(hits, old) if l.strip()) and any(hits):
            got = [h for h in hits if h]; f0 = got[0][0]; idx = [i for _, i in got]
            if all(f == f0 for f, _ in got) and idx == list(range(idx[0], idx[0] + len(idx))):
                # edit in place: the block of non-blank lines is contiguous in one fragment
                lo, hi = idx[0], idx[-1]; ls = dict(frags)[f0]
                k0 = next(k for k, l in enumerate(old) if l.strip()); k1 = max(k for k, l in enumerate(old) if l.strip())
                lo -= k0; hi += len(old) - 1 - k1
                if 0 <= lo and hi < len(ls) and ls[lo:hi + 1] == old:
                    repl[(f0, lo)] = (hi, run); dels |= {(f0, x) for x in range(lo, hi + 1)}; continue
        dels |= {h for h in hits if h}
        if tag in ("insert", "replace") and any(l.strip() for l in run):
            adds.append((f"{slot_of(i1)}/{name}.md", run))
    for f in sorted({f for f, _ in dels}):
        keep = []
        for i, l in enumerate(dict(frags)[f]):
            if (f, i) in repl: keep += repl[(f, i)][1]
            if (f, i) not in dels: keep.append(l)
        if keep: pathlib.Path(f).write_bytes("".join(keep).encode())
        else: os.remove(f)
        n = sum(1 for g, _ in dels if g == f); r = sum(1 for g, _ in repl if g == f)
        notes.append(f"{c}: {name}: " + (f"edited {r} block(s) in place in {f}" if r else f"removed {n} line(s) from {f}"))
    after = "".join(l for _, ls in frag_lines(Tree(), d) for l in ls) if dels and adds else "".join(l for _, _, l in flat)
    for f, run in adds:
        text = "".join(run)
        if not own and ("\n" + text) in ("\n" + after): continue  # the merged fragments already have this run
        p = pathlib.Path(f); old = p.read_bytes().decode() if p.is_file() else ""
        if old and not old.endswith("\n"): old += "\n"
        if not text.endswith("\n"): text += "\n"
        p.parent.mkdir(parents=True, exist_ok=True); p.write_bytes((old + text).encode())
        notes.append(f"{c}: {name}: moved {len(run)} line(s) into {f}")
    return True


def apply_json(w, c, d, gen, comb, name, notes, own, base=None):
    """Move the pins `comb` adds to or drops from `gen` into the working fragments.

    A pin the side added since `base` that the merged fragments lack (a fragment
    conflict resolved without it) is carried too: the other side cannot have removed it.
    """
    try: a, b = unique_json(gen), unique_json(comb)
    except ValueError as e: notes.append(f"{c}: {name}'s file is not JSON ({e}); left"); return False
    try:
        fragment_op(w, "objects", objects=[a, b])
        cur = fragment_op(w)["merged"]
    except Error as e: notes.append(str(e)); return False
    desired = dict(cur); ok = True; ignored = []
    for k, v in b.items():
        if own and base is not None and a.get(k) == v and k not in cur and k not in base:
            desired[k] = v; notes.append(f"{c}: {name}: carried {k}, missing from the merged fragments")
        if a.get(k) == v or cur.get(k) == v: continue
        if own and k in a: ignored.append(k); continue
        if k in cur and (own or cur[k] != a.get(k)):
            notes.append(f"{c}: {k} changed on both sides; left"); ok = False; continue
        desired[k] = v
    for k in a:
        if not own and k not in b and k in cur:
            if cur[k] == a[k]: desired.pop(k, None)
            else: notes.append(f"{c}: {name} removed {k}, changed on the other side; left"); ok = False
    if ignored: notes.append(f"{c}: {name}: kept its fragments' axiom sets over the combined file's for {len(ignored)} pin(s): "
                             + ", ".join(ignored[:3]))
    if not ok: return False
    try: plan = fragment_op(w, "plan", desired)
    except Error as e: notes.append(str(e)); return False
    for f, raw in plan["writes"].items():
        p = pathlib.Path(f); p.parent.mkdir(parents=True, exist_ok=True); p.write_bytes(raw.encode())
    for f in plan["deletes"]: pathlib.Path(f).unlink()
    changed = len(plan["writes"]) + len(plan["deletes"])
    if changed: notes.append(f"{c}: {name}: {changed} pins fragment(s) updated")
    return True


def main(argv):
    opts = {"--lane": None, "--ours-lane": None}; flags = set(); i = 0
    while i < len(argv):
        x = argv[i]
        if x in opts:
            if i + 1 >= len(argv): raise Error(f"{x} needs a value")
            opts[x] = argv[i + 1]; i += 2; continue
        if x not in ("--check", "--resolve", "--force"): raise Error(f"unknown argument {x}")
        flags.add(x); i += 1
    if len(flags & {"--check", "--resolve"}) > 1: raise Error("--check and --resolve exclude each other")
    if "--resolve" in flags: return resolve(opts["--lane"], opts["--ours-lane"])
    if opts["--lane"] or opts["--ours-lane"]: raise Error("--lane needs --resolve")
    return write_mode("--check" in flags, "--force" in flags)


if __name__ == "__main__":
    try:
        os.chdir(git("rev-parse", "--show-toplevel").decode().strip())
        sys.exit(main(sys.argv[1:]))
    except Error as e:
        print("fragments: " + str(e), file=sys.stderr); sys.exit(2)
