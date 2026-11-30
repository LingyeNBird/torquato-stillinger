"""Strict-jamming LP test for periodic 3D sphere packings (unit diameter) + saturation check.

Strict jamming (first order, Donev–Torquato–Stillinger–Connelly): no nontrivial (dx, eps) with
  r_ij . (dx_j - dx_i + eps r_ij) >= 0 for all contacts, tr(eps) <= 0, eps symmetric.
Test: maximize random objectives over the cone intersected with a box; jammed iff all optima ~ 0."""
import numpy as np, itertools
from scipy.optimize import linprog
from scipy.spatial import Delaunay

def contacts(X, L, tol=1e-6):
    """X: N x 3 positions, L: 3x3 box (rows = lattice vectors). Returns list (i,j,r)."""
    N = len(X); out = []
    inv = np.linalg.inv(L)
    for i in range(N):
        for j in range(N):
            d = X[j] - X[i]
            f = d @ inv; f -= np.round(f); d0 = f @ L
            for n in itertools.product([-1, 0, 1], repeat=3):
                r = d0 + np.array(n) @ L
                dist = np.linalg.norm(r)
                if dist < 1e-9: continue
                if dist < 1 - 1e-6: raise ValueError(f"overlap {i} {j} {dist}")
                if abs(dist - 1) < tol and (i < j or (i == j and tuple(n) > (0, 0, 0))):
                    out.append((i, j, r / dist))
    # dedupe
    seen = set(); res = []
    for i, j, r in out:
        key = (i, j, tuple(np.round(r, 6)))
        if key in seen: continue
        seen.add(key); res.append((i, j, r))
    return res

EPS_IDX = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]

def jam_test(X, L, trials=30, strict=True, seed=0, tol=1e-6):
    N = len(X); C = contacts(X, L, tol)
    nv = 3 * N + (6 if strict else 0)
    A = []
    for i, j, r in C:
        row = np.zeros(nv)
        row[3 * j:3 * j + 3] += r; row[3 * i:3 * i + 3] -= r
        if strict:
            for k, (a, b) in enumerate(EPS_IDX):
                row[3 * N + k] += r[a] * r[b] * (1 if a == b else 2)
        A.append(-row)  # -row . v <= 0
    b = [0.0] * len(A)
    if strict:
        tr = np.zeros(nv); tr[3 * N:3 * N + 3] = 1; A.append(tr); b.append(0.0)
    bounds = [(-1, 1)] * nv
    for k in range(3): bounds[k] = (0, 0)  # fix sphere 0
    rng = np.random.default_rng(seed); worst = 0
    for _ in range(trials):
        c = rng.normal(size=nv)
        res = linprog(-c, A_ub=np.array(A), b_ub=b, bounds=bounds, method="highs")
        if res.status != 0: return None, len(C)
        worst = max(worst, -res.fun)
    deg = np.bincount([i for i, _, _ in C] + [j for _, j, _ in C], minlength=N)
    return worst, len(C), deg

def max_hole(X, L, reps=1):
    """Largest empty-sphere radius (Delaunay circumradius) in the periodic packing; saturated iff < 1."""
    pts = [X + np.array(n) @ L for n in itertools.product(range(-reps, reps + 1), repeat=3)]
    P = np.vstack(pts); tri = Delaunay(P); best = 0
    inv = np.linalg.inv(L)
    for s in tri.simplices:
        V = P[s]; A = 2 * (V[1:] - V[0]); bb = (V[1:] ** 2).sum(1) - (V[0] ** 2).sum()
        try: c = np.linalg.solve(A, bb)
        except np.linalg.LinAlgError: continue
        f = c @ inv
        if np.all((f >= 0) & (f < 1)):
            best = max(best, np.linalg.norm(V[0] - c))
    return best

def fcc(n=2):
    a = np.sqrt(2); base = np.array([[0, 0, 0], [.5, .5, 0], [.5, 0, .5], [0, .5, .5]]) * a
    X = [b + a * np.array(c) for c in itertools.product(range(n), repeat=3) for b in base]
    return np.array(X), np.eye(3) * a * n

def bcc(n=2):
    a = 2 / np.sqrt(3); base = np.array([[0, 0, 0], [.5, .5, .5]]) * a
    X = [b + a * np.array(c) for c in itertools.product(range(n), repeat=3) for b in base]
    return np.array(X), np.eye(3) * a * n

def sc(n=2):
    X = [np.array(c, float) for c in itertools.product(range(n), repeat=3)]
    return np.array(X), np.eye(3) * n

if __name__ == "__main__":
    for name, f in [("fcc", fcc), ("bcc", bcc), ("sc", sc)]:
        X, L = f(2)
        w, nc, deg = jam_test(X, L)
        print(name, "contacts", nc, "max motion", round(w, 6), "hole", round(max_hole(X, L), 4))
