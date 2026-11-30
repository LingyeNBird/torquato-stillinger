"""Split N - mu into the vertical part A(x2) (chord sums) and the horizontal sawtooth part E(x).

A(x2) = (2/L) sum_r g(y_r - x2) - rho_r*pi*R^2/L,   g(t) = sqrt(R^2 - t^2)
E(x)  = N(x,R) - (2/L) sum_r g(y_r - x2)
Reports rms(A), sup|A| and mean(E^2) for several slab orders.
"""
import sys, math
import numpy as np
sys.path.insert(0, "experiments")
from variance_scan import rows_for, seq_named, L, counts

rng = np.random.default_rng(3)
radii = [25, 50, 100, 200, 400, 800]
for name in ["periodic", "fibonacci", "thue_morse", "abb_aab", "abbbb_a"]:
    omega = seq_named(name, 200000, rng)
    ys, offs, ymax = rows_for(omega)
    rho = len(ys) / ymax
    line = []
    for R in radii:
        ns = 3000
        xs = rng.uniform(0, L, ns)
        yc = rng.uniform(R, ymax - R, ns)
        N = counts(ys, offs, xs, yc, R).astype(float)
        lo = np.searchsorted(ys, yc - R); hi = np.searchsorted(ys, yc + R, side="right")
        S = np.array([np.sqrt(np.maximum(R*R - (ys[lo[i]:hi[i]] - yc[i])**2, 0)).sum() for i in range(ns)])
        A = 2 / L * S - rho * math.pi * R * R / L
        E = N - 2 / L * S
        line.append((R, np.sqrt(np.mean(A**2)), np.max(np.abs(A)), np.mean(E**2)))
    lr = np.log(radii)
    sA = np.polyfit(lr, np.log([v[1] for v in line]), 1)[0]
    sE = np.polyfit(lr, np.log([v[3] for v in line]), 1)[0]
    print(f"{name:11s} rms(A)~R^{sA:4.2f}  mean(E^2)~R^{sE:4.2f}   "
          + " ".join(f"[R={R}: rmsA={a:.2f} supA={s:.1f} E2={e:.1f}]" for R, a, s, e in line), flush=True)
