"""Vertical part of the 3D number variance for glued block laminates:
   Var_y[ (pi/A) sum_i (R^2-(z_i-y)^2)_+ ] / R^3 ; hyperuniform needs -> 0."""
import numpy as np
from glue import canon
A = 7 * np.sqrt(3) / 2                                    # CSL cell area
blk = {}
NA, NB = 5, 6
for n in [NA, NB]:
    X, L = canon(n); blk[n] = (np.sort(X[:, 2] - X[:, 2].min()), L[2, 2])
NA, NB = 5, 6
for n in [NA, NB]:
    m = len(blk[n][0]); print(f"block n={n}: mass {m}, height {blk[n][1]:.6f}, mass/height {m/blk[n][1]:.6f}")

def zs(word):
    out = []; z = 0
    for c in word:
        zz, h = blk[NA if c == "a" else NB]; out.append(zz + z); z += h
    return np.concatenate(out), z

def word(sig, k):
    w = "a"
    for _ in range(k): w = "".join(sig[c] for c in w)
    return w

def vvar(z, H, R, ny=4000, seed=0):
    rho = len(z) / H; rng = np.random.default_rng(seed)
    ys = rng.uniform(R, H - R, ny); vals = []
    for y in ys:
        lo, hi = np.searchsorted(z, [y - R, y + R]); t = z[lo:hi] - y
        vals.append(np.pi / A * ((R * R - t * t).sum() - rho * 4 * R ** 3 / 3))
    return np.var(vals)

tests = {"a^5b/ab (non-hyperuniform claim)": word({"a": "aaaaab", "b": "ab"}, 6),
         "Thue-Morse (control: hyperuniform)": word({"a": "ab", "b": "ba"}, 15),
         "Fibonacci a->ab,b->a (control)": word({"a": "ab", "b": "a"}, 20),
         "periodic (ab) (control)": "ab" * 20000}
for name, w in tests.items():
    z, H = zs(w)
    print(name, "blocks", len(w), " Var/R^3 at R=", end="")
    for R in [10, 30, 100, 300, 1000]:
        if 2 * R < H / 4: print(f" {R}:{vvar(z, H, R)/R**3:.4g}", end="")
    print(flush=True)
