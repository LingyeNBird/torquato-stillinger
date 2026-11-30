"""3D laminate, vertical part: planes at the Σ7 row heights (slab types A/B have different
plane densities), each plane a uniform areal density. For a ball of radius R centred at height y,
A3(y) = π Σ_r (R² - (y_r - y)²)_+ - ρ (4/3) π R³.  Hyperuniform (vertical part) iff rms A3 = o(R^{3/2}).

Prediction: rms A3 ~ R^{max(1, 2 + β)}, β = ln|λ₂| / ln λ₁; threshold |λ₂| < λ₁^{-1/2}.
"""
import sys, math
import numpy as np
sys.path.insert(0, "experiments")
from variance_scan import rows_for, substitution

seqs = {
    # name: (rules, λ1, λ2)
    "TM ab/ba":          ({"a": "ab", "b": "ba"}, 2.0, 0.0),
    "Fibonacci ab/a":    ({"a": "ab", "b": "a"}, (1 + 5 ** .5) / 2, (1 - 5 ** .5) / 2),
    "aab/ab (det 1)":    ({"a": "aab", "b": "ab"}, (3 + 5 ** .5) / 2, (3 - 5 ** .5) / 2),
    "aaab/ab (det 2)":   ({"a": "aaab", "b": "ab"}, 2 + 2 ** .5, 2 - 2 ** .5),
    "aaaab/ab (det 3)":  ({"a": "aaaab", "b": "ab"}, (5 + 13 ** .5) / 2, (5 - 13 ** .5) / 2),
    "aaaaab/abb":        ({"a": "aaaaab", "b": "abb"}, None, None),
    "period doubling":   ({"a": "ab", "b": "aa"}, 2.0, -1.0),
    "abbbb/a (non-Pisot)": ({"a": "abbbb", "b": "a"}, (1 + 17 ** .5) / 2, (1 - 17 ** .5) / 2),
}
rng = np.random.default_rng(7)
radii = np.array([100, 200, 400, 800, 1600, 3200])
for name, (rules, l1, l2) in seqs.items():
    if l1 is None:
        M = np.array([[rules["a"].count("a"), rules["b"].count("a")], [rules["a"].count("b"), rules["b"].count("b")]], float)
        ev = sorted(np.linalg.eigvals(M), key=lambda z: -abs(z)); l1, l2 = ev[0].real, ev[1].real
    omega = substitution(rules, 400_000)
    ys, _, ymax = rows_for(omega)
    rho = len(ys) / ymax
    rms = []
    for R in radii:
        yc = rng.uniform(R, ymax - R, 600)
        lo = np.searchsorted(ys, yc - R); hi = np.searchsorted(ys, yc + R)
        A = np.array([math.pi * np.sum(R * R - (ys[lo[i]:hi[i]] - yc[i]) ** 2) for i in range(len(yc))])
        A -= rho * 4 / 3 * math.pi * R ** 3
        rms.append(np.sqrt(np.mean(A ** 2)))
    slope = np.polyfit(np.log(radii[2:]), np.log(rms[2:]), 1)[0]
    beta = math.log(abs(l2)) / math.log(l1) if abs(l2) > 0 else -math.inf
    pred = max(1.0, 2 + beta)
    thr = abs(l2) < l1 ** -0.5
    print(f"{name:22s} λ2={l2:+.3f} β={beta:+.3f}  rms A3 ~ R^{slope:.2f} (pred {pred:.2f})  "
          f"σ²~R^{2*slope:.2f} vs R³ → {'HU' if 2*slope < 3 - 0.05 else 'NOT HU'}  "
          f"[threshold predicts {'HU' if thr else 'NOT HU'}]", flush=True)
