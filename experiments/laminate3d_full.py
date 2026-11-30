"""Full 3D layered point set: planes Z² + offset at the Σ7 row heights (slab-dependent spacing).
Number variance of balls of radius R (centres uniform), split into vertical A3 and horizontal E."""
import sys, math
import numpy as np
sys.path.insert(0, "experiments")
from variance_scan import rows_for, substitution
rng = np.random.default_rng(11)
seqs = {"TM ab/ba": {"a": "ab", "b": "ba"}, "aaab/ab (det 2)": {"a": "aaab", "b": "ab"},
        "aaaab/ab (det 3)": {"a": "aaaab", "b": "ab"}}
radii = [20, 40, 80, 160]
for name, rules in seqs.items():
    omega = substitution(rules, 60000)
    ys, _, ymax = rows_for(omega)
    rho3 = len(ys) / ymax                      # planes per unit height, each of areal density 1
    offs = rng.uniform(0, 1, (len(ys), 2))     # fixed in-plane offsets per plane
    res = []
    for R in radii:
        ns = 250
        V = []; Av = []; Ev = []
        for _ in range(ns):
            y = rng.uniform(R, ymax - R); u = rng.uniform(0, 1, 2)
            lo = np.searchsorted(ys, y - R); hi = np.searchsorted(ys, y + R)
            N = 0; A = 0.0
            for r in range(lo, hi):
                r2 = R * R - (ys[r] - y) ** 2
                if r2 <= 0: continue
                c = u + offs[r]; rr = math.sqrt(r2)
                j = np.arange(math.ceil(c[1] - rr), math.floor(c[1] + rr) + 1)
                w = np.sqrt(np.maximum(r2 - (j - c[1]) ** 2, 0))
                N += int(np.sum(np.floor(c[0] + w) - np.ceil(c[0] - w) + 1))
                A += math.pi * r2
            mu = rho3 * 4 / 3 * math.pi * R ** 3
            V.append(N - mu); Av.append(A - mu); Ev.append(N - A)
        V, Av, Ev = map(np.array, (V, Av, Ev))
        res.append((R, np.mean(V ** 2), np.mean(Av ** 2), np.mean(Ev ** 2)))
    lr = np.log([r[0] for r in res])
    sl = [np.polyfit(lr, np.log([r[i] for r in res]), 1)[0] for i in (1, 2, 3)]
    print(f"{name:18s} σ²~R^{sl[0]:.2f}  A3²~R^{sl[1]:.2f}  E²~R^{sl[2]:.2f}   " +
          " ".join(f"[R={R}: σ²/R³={v/R**3:.3f} E²/R²={e/R**2:.2f}]" for R, v, a, e in res), flush=True)
