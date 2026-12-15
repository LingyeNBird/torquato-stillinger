"""Dimension-uniform heuristic check: vertical variance with kernel (R^2-t^2)_+^{(d-1)/2} on 1D plane sequences
from substitutions (unit masses at tile endpoints).
Predicted: Var/R^d ~ R^{max(d - 2 + 2*beta, -1)} (beta = ln|l2|/ln l1, surface-area floor -1),
hyperuniform iff beta < 1 - d/2.

Notes:
- For Thue-Morse (a -> ab, b -> ba), the Perron-Frobenius left eigenvector is (1, 1), which collapses
  unit-mass endpoints to the integer lattice Z; we therefore use unequal tile lengths (1, sqrt(2))
  for genuine Thue-Morse spacing (and also show the lattice Z control).
- Radii are shifted by an irrational offset and averaged over 5 small jitters around each R to avoid
  commensurability artifacts (for integer 2R on Z, d=5 Euler-Maclaurin endpoint terms cancel identically)."""
import math
import numpy as np

def build(sig, k, start="a", custom_ell=None):
    w = start
    for _ in range(k):
        w = "".join(sig[c] for c in w)
    letters = sorted(sig)
    M = np.array([[sig[c].count(e) for c in letters] for e in letters], float)
    if custom_ell is not None:
        ell = np.array(custom_ell, float)
    else:
        ev, V = np.linalg.eig(M.T)
        i = np.argmax(ev.real)
        ell = np.abs(V[:, i].real)
        ell /= ell.min()
    lam = sorted(np.abs(np.linalg.eigvals(M)))[::-1]
    beta = np.log(lam[1]) / np.log(lam[0]) if lam[1] > 1e-12 else -np.inf
    z = np.concatenate([[0.0], np.cumsum([ell[letters.index(c)] for c in w])])
    return z, beta

def var_jittered(z, R, d, ny=20000, seed=1):
    H = z[-1]
    rho = len(z) / H
    rng = np.random.default_rng(seed)
    p = (d - 1) / 2
    from scipy.special import beta as B
    vavg = 0.0
    for j in range(5):
        Rj = R + math.pi / 10.0 + (j + 0.37) * 0.19
        mean = rho * Rj ** (2 * p + 1) * B(0.5, p + 1)
        vals = []
        for y in rng.uniform(Rj, H - Rj, ny // 5):
            lo, hi = np.searchsorted(z, [y - Rj, y + Rj])
            t = z[lo:hi] - y
            vals.append((np.clip(Rj * Rj - t * t, 0, None) ** p).sum() - mean)
        vavg += np.var(vals) / (Rj ** d)
    return vavg / 5.0

subs = {
    "TM (lattice, l=1,1)": ({"a": "ab", "b": "ba"}, 18, (1.0, 1.0)),
    "TM (unequal, l=1,sqrt2)": ({"a": "ab", "b": "ba"}, 18, (1.0, math.sqrt(2.0))),
    "Fib (ab/a)": ({"a": "ab", "b": "a"}, 27, None),
    "aaab/ab": ({"a": "aaab", "b": "ab"}, 9, None),
    "a5b/ab": ({"a": "aaaaab", "b": "ab"}, 7, None),
    "ab^3/a^2b (non-Pisot)": ({"a": "abbb", "b": "aab"}, 9, None),
}
Rs = [30, 100, 300, 1000, 3000]
for d in [3, 4, 5]:
    print(f"d={d}: fitted exponent of Var/R^d (non-integer jittered radii) vs predicted max(d-2+2*beta, -1)")
    for name, (s, k, ell) in subs.items():
        z, beta = build(s, k, custom_ell=ell)
        R_means = [R + math.pi / 10.0 + 2.37 * 0.19 for R in Rs if 4 * (R + math.pi / 10.0 + 2.37 * 0.19) < z[-1]]
        v = [var_jittered(z, R, d) for R in Rs[:len(R_means)]]
        slope = np.polyfit(np.log(R_means), np.log(v), 1)[0]
        pred = -1.0 if math.isinf(beta) else max(d - 2 + 2 * beta, -1.0)
        print(f"   {name:26s} beta={beta:7.3f}  fit {slope:+6.2f}  predicted {pred:+6.2f}", flush=True)
