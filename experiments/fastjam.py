"""Vectorized contacts / rattler removal / strict-jamming LP (sparse) / saturation for large glued approximants."""
import numpy as np, itertools
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix, vstack
from scipy.spatial import cKDTree
from jam3d import EPS_IDX

def lll3(L):
    """crude basis reduction (pairwise size reduction until stable)"""
    L = L.copy()
    for _ in range(50):
        ch = False
        for i in range(3):
            for j in range(3):
                if i == j: continue
                m = np.round(L[i] @ L[j] / (L[j] @ L[j]))
                if m != 0 and np.linalg.norm(L[i] - m * L[j]) < np.linalg.norm(L[i]) - 1e-12:
                    L[i] = L[i] - m * L[j]; ch = True
        if not ch: break
    return L

def contacts(X, L, tol):
    L = lll3(L); inv = np.linalg.inv(L)
    F = (X @ inv) % 1.0; Xw = F @ L
    imgs = []; idx = []
    for n in itertools.product([-1, 0, 1], repeat=3):
        imgs.append(Xw + np.array(n) @ L); idx.append(np.arange(len(X)))
    P = np.vstack(imgs); I = np.concatenate(idx)
    tree = cKDTree(P); out = []; mind = 9
    for i, js in enumerate(tree.query_ball_point(Xw, 1 + tol)):
        for k in js:
            r = P[k] - Xw[i]; d = np.linalg.norm(r); j = I[k]
            if d < 1e-9: continue
            mind = min(mind, d)
            if (i < j) or (i == j and tuple(r) > (0, 0, 0)):
                if abs(d - 1) <= tol: out.append((i, j, r / d))
    if mind < 1 - 1e-6: raise ValueError(f"overlap {mind}")
    return out

def rattlers(X, L, tol):
    keep = np.arange(len(X))
    while True:
        C = contacts(X[keep], L, tol); nb = [[] for _ in keep]
        for i, j, r in C: nb[i].append(r); nb[j].append(-r)
        bad = np.zeros(len(keep), bool)
        for k, R in enumerate(nb):
            if len(R) < 4: bad[k] = True; continue
            R = np.array(R)
            for c in np.vstack([np.eye(3), -np.eye(3)]):
                res = linprog(-c, A_ub=R, b_ub=np.zeros(len(R)), bounds=[(-1, 1)] * 3, method="highs")
                if -res.fun > 1e-9: bad[k] = True; break
        if not bad.any(): return keep, C
        keep = keep[~bad]

def jam_test(X, L, C, trials=12, seed=0):
    N = len(X); nv = 3 * N + 6; A = lil_matrix((len(C) + 1, nv))
    for m, (i, j, r) in enumerate(C):
        for a in range(3): A[m, 3 * j + a] -= r[a]; A[m, 3 * i + a] += r[a]
        for k, (a, b) in enumerate(EPS_IDX): A[m, 3 * N + k] -= r[a] * r[b] * (1 if a == b else 2)
    for k in range(3): A[len(C), 3 * N + k] = 1
    A = csr_matrix(A); b = np.zeros(len(C) + 1)
    bounds = [(-1, 1)] * nv; bounds[0] = bounds[1] = bounds[2] = (0, 0)
    rng = np.random.default_rng(seed); worst = 0
    for _ in range(trials):
        res = linprog(-rng.normal(size=nv), A_ub=A, b_ub=b, bounds=bounds, method="highs")
        if res.status != 0: return None
        worst = max(worst, -res.fun)
    return worst

def max_hole(X, L, samples=200000, seed=0):
    """max over sampled points (then locally refined) of the distance to the nearest centre; saturated iff < 1."""
    L = lll3(L); inv = np.linalg.inv(L); Xw = ((X @ inv) % 1) @ L
    P = np.vstack([Xw + np.array(n) @ L for n in itertools.product([-1, 0, 1], repeat=3)])
    tree = cKDTree(P); rng = np.random.default_rng(seed)
    Q = rng.random((samples, 3)) @ L; d, _ = tree.query(Q)
    top = Q[np.argsort(-d)[:200]]; best = d.max()
    for q in top:                                   # pattern search ascent
        step = 0.05; dq = tree.query(q)[0]
        while step > 1e-6:
            moved = False
            for e in np.vstack([np.eye(3), -np.eye(3)]):
                d2 = tree.query(q + step * e)[0]
                if d2 > dq: q, dq, moved = q + step * e, d2, True; break
            if not moved: step /= 2
        best = max(best, dq)
    return best
