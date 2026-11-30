"""Critical case |λ2| = 1: growth of the vertical part A(y) = (2/L)Σ_r g(y_r - y) - μ.

abb/aab : λ = 3, -1     aab/abb : λ = 3, +1     (both have letter frequencies 1/2).
Reports rms(A)/R and sup|A|/R over random window heights, for growing R.
"""
import sys, math
import numpy as np
sys.path.insert(0, "experiments")
from variance_scan import rows_for, substitution, L

rng = np.random.default_rng(5)
seqs = {"abb_aab(λ2=-1)": {"a": "abb", "b": "aab"}, "aab_abb(λ2=+1)": {"a": "aab", "b": "abb"},
        "fibonacci": {"a": "ab", "b": "a"}}
radii = [50, 100, 200, 400, 800, 1600, 3200]
for name, rules in seqs.items():
    omega = substitution(rules, 1_500_000)
    ys, offs, ymax = rows_for(omega)
    rho = len(ys) / ymax
    out = []
    for R in radii:
        ns = 1500
        yc = rng.uniform(R, ymax - R, ns)
        lo = np.searchsorted(ys, yc - R); hi = np.searchsorted(ys, yc + R, side="right")
        S = np.array([np.sqrt(np.maximum(R*R - (ys[lo[i]:hi[i]] - yc[i])**2, 0)).sum() for i in range(ns)])
        A = 2 / L * S - rho * math.pi * R * R / L
        out.append((R, np.sqrt(np.mean(A**2)) / R, np.max(np.abs(A)) / R))
    print(f"{name:16s} " + "  ".join(f"R={R}: rms/R={a:.3f} sup/R={b:.3f}" for R, a, b in out), flush=True)
