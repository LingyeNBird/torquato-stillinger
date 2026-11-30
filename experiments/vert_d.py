"""Dimension-uniform heuristic check: vertical variance with kernel (R^2-t^2)_+^{(d-1)/2} on 1D plane sequences
from substitutions (unit masses at tile endpoints, tile lengths = PF left eigenvector, as in the Lean models).
Predicted: Var ~ R^{2(d-1)+2*beta} (beta = ln|l2|/ln l1), hyperuniform iff Var/R^d -> 0 iff beta < 1 - d/2."""
import numpy as np
def build(sig, k, start="a"):
    w = start
    for _ in range(k): w = "".join(sig[c] for c in w)
    letters = sorted(sig); M = np.array([[sig[c].count(e) for c in letters] for e in letters], float)
    ev, V = np.linalg.eig(M.T); i = np.argmax(ev.real); ell = np.abs(V[:, i].real); ell /= ell.min()
    lam = sorted(np.abs(np.linalg.eigvals(M)))[::-1]
    beta = np.log(lam[1]) / np.log(lam[0]) if lam[1] > 1e-12 else -np.inf
    z = np.concatenate([[0], np.cumsum([ell[letters.index(c)] for c in w])]); return z, beta
def var(z, R, d, ny=3000, seed=1):
    H = z[-1]; rho = len(z) / H; rng = np.random.default_rng(seed); p = (d - 1) / 2
    # rho * int (R^2-t^2)^p dt over [-R,R] = rho * R^{2p+1} * B(1/2, p+1)
    from scipy.special import beta as B
    mean = rho * R ** (2 * p + 1) * B(0.5, p + 1); vals = []
    for y in rng.uniform(R, H - R, ny):
        lo, hi = np.searchsorted(z, [y - R, y + R]); t = z[lo:hi] - y
        vals.append((np.clip(R * R - t * t, 0, None) ** p).sum() - mean)
    return np.var(vals)
subs = {"TM": ({"a": "ab", "b": "ba"}, 18), "Fib": ({"a": "ab", "b": "a"}, 27),
        "aaab/ab": ({"a": "aaab", "b": "ab"}, 9), "a5b/ab": ({"a": "aaaaab", "b": "ab"}, 7),
        "non-Pisot a->aab? (abbb/aab)": ({"a": "abbb", "b": "aab"}, 9)}
Rs = [30, 100, 300, 1000, 3000]
for d in [3, 4, 5]:
    print(f"d={d}: fitted exponent of Var/R^d  (negative => hyperuniform) vs predicted 2(d-1)+2beta-d")
    for name, (s, k) in subs.items():
        z, beta = build(s, k); v = [var(z, R, d) / R ** d for R in Rs if 4 * R < z[-1]]
        slope = np.polyfit(np.log(Rs[:len(v)]), np.log(v), 1)[0]
        print(f"   {name:28s} beta={beta:7.3f}  fit {slope:6.2f}  predicted {2*(d-1)+2*beta-d:6.2f}", flush=True)
