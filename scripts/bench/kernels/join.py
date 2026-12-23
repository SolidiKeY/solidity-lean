import re, sys
cmp_log, nan_log = sys.argv[1], sys.argv[2]
rows = {}
for l in open(cmp_log):
    m = re.match(r'CMP \S+ (\S+) lean4lean_ms=(\d+) cpp_us=(\d+)', l)
    if m: rows[m[1]] = [int(m[3]) / 1e6, int(m[2]) / 1e3, None]
for l in open(nan_log):
    m = re.match(r'TIME (\d+) (\S+)', l)
    if m and m[2] in rows: rows[m[2]][2] = int(m[1]) / 1e6
tot = [sum(r[i] or 0 for r in rows.values()) for i in range(3)]
miss = [n for n, r in rows.items() if r[2] is None]
print(f"{len(rows)} declarations, nanoda missing {len(miss)}: {miss[:5]}")
print(f"{'declaration':62} {'C++ s':>8} {'lean4lean s':>11} {'nanoda s':>9}")
for n, r in sorted(rows.items(), key=lambda kv: -kv[1][0])[:int(sys.argv[3]) if len(sys.argv) > 3 else 12]:
    print(f"{n[-62:]:62} {r[0]:8.2f} {r[1]:11.2f} {(r[2] or 0):9.2f}")
print(f"{'TOTAL':62} {tot[0]:8.1f} {tot[1]:11.1f} {tot[2]:9.1f}")
print(f"ratio vs C++: lean4lean {tot[1]/tot[0]:.2f}x  nanoda {tot[2]/tot[0]:.2f}x")
