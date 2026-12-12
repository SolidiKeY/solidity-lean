"""Parse the benchmark corpus census (`md%` entries) from the Lean sources."""
import os, re

CENSUS_FILES = ("Solidity/Examples/BenchmarkCorpus/CorpusCensus.lean",
                "Solidity/Examples/BenchmarkCorpus/CorpusStatement.lean")
CENSUS_DEFS = ("census1", "census2")
CORPUS_DIR = "Solidity/Examples/Benchmark"
VERDICTS = {"✓": "proved", "✗": "refuted", "⁇": "unknown"}

_TOK = re.compile(r'''md%|«[^»]*»|\s+|--[^\n]*|"(?:[^"\\]|\\.)*"|[A-Za-z_][A-Za-z0-9_'.!?]*|[✓✗⁇{}\[\]:,]|.''', re.S)


def tokens(text):
    for m in _TOK.finditer(text):
        t = m.group(0)
        if t.isspace() or t.startswith("--"): continue
        yield t


def unquote(s):
    return re.sub(r'\\(.)', lambda m: {"n": "\n", "t": "\t"}.get(m.group(1), m.group(1)), s[1:-1])


def strip_block_comments(text):
    """`text` with `/- -/` block comments (nested) removed; `--` line comments and string
    literals are copied through untouched, so a `/-` inside them opens nothing."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i): depth += 1; i += 2
                elif text.startswith("-/", i): depth -= 1; i += 2
                else: i += 1
            if depth: raise ValueError("unterminated block comment")
            out.append(" "); continue
        if text.startswith("--", i):
            j = text.find("\n", i); j = n if j < 0 else j
            out.append(text[i:j]); i = j; continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"': j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1]); i = j + 1; continue
        out.append(text[i]); i += 1
    return "".join(out)


def census_region(text, name):
    """The token list of `def <name> : List Entry := [ ... ]`."""
    m = re.search(r"^def\s+" + re.escape(name) + r"\s*:\s*List\s+Entry\s*:=\s*\[", text, re.M)
    if not m: return None
    toks, depth, out = tokens(text[m.end():]), 1, []
    for t in toks:
        if t == "[": depth += 1
        elif t == "]":
            depth -= 1
            if depth == 0: return out
        out.append(t)
    raise ValueError(f"{name}: unterminated list")


def parse_entries(toks):
    """Entries {module, gap, contracts: [{contract, specs: [{fn, verdict, ref}]}]} from md% tokens."""
    entries, i = [], 0

    def expect(t):
        nonlocal i
        if toks[i] != t: raise ValueError(f"expected {t!r} at token {i}, got {toks[i]!r}")
        i += 1

    while i < len(toks):
        if toks[i] == ",": i += 1; continue
        expect("md%")
        mod = toks[i]; i += 1
        gap = ""
        if toks[i].startswith('"'): gap = unquote(toks[i]); i += 1
        expect("{")
        contracts = []
        while toks[i] != "}":
            if toks[i] == ",": i += 1; continue
            cname = toks[i]; i += 1; expect(":"); expect("[")
            specs = []
            while toks[i] != "]":
                if toks[i] == ",": i += 1; continue
                fn = toks[i].strip("«»"); i += 1
                sym = toks[i]; i += 1
                if sym not in VERDICTS: raise ValueError(f"{mod}.{cname}.{fn}: no verdict symbol, got {sym!r}")
                ref = None
                if toks[i] not in (",", "]"): ref = toks[i]; i += 1
                specs.append({"fn": fn, "verdict": VERDICTS[sym], "ref": ref})
            expect("]")
            contracts.append({"contract": cname, "specs": specs})
        expect("}")
        entries.append({"module": mod, "gap": gap, "contracts": contracts})
    return entries


def load(root):
    entries = []
    for f, name in zip(CENSUS_FILES, CENSUS_DEFS):
        with open(os.path.join(root, f), encoding="utf-8") as h: text = strip_block_comments(h.read())
        toks = census_region(text, name)
        if toks is None: raise ValueError(f"{f}: no `def {name} : List Entry := [` found")
        entries += parse_entries(toks)
    return entries


def corpus_modules(root):
    """Module suffixes (after Solidity.Examples.Benchmark.) of every *.lean under the corpus."""
    base = os.path.join(root, CORPUS_DIR); out = []
    for d, _, fs in os.walk(base):
        for f in fs:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(d, f), base)[:-5]
                out.append(rel.replace(os.sep, "."))
    return sorted(out)
