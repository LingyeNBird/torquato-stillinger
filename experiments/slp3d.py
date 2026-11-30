"""Torquato–Jiao sequential LP (SLP) compression of a periodic packing: from a start state, repeatedly
solve  min tr(eps)  s.t. linearized non-overlap for near pairs, |dx|<=D, |eps|<=E; ends in a jammed state."""
import numpy as np, itertools
from scipy.optimize import linprog
from jam3d import EPS_IDX

def near_pairs(X, L, cut):
    N = len(X); inv = np.linalg.inv(L); out = []
    for i in range(N):
        for j in range(i, N):
            d = X[j] - X[i]; f = d @ inv; f -= np.round(f); d0 = f @ L
            for n in itertools.product([-1, 0, 1], repeat=3):
                if i == j and n <= (0, 0, 0): continue
                r = d0 + np.array(n) @ L
                if r @ r < cut ** 2: out.append((i, j, r))
    return out

def mindist(X, L):
    P = near_pairs(X, L, 1.5)
    return min(np.linalg.norm(r) for _, _, r in P)

def slp(X, L, steps=200, D=0.1, E=0.02, cut=1.6, tol=1e-9, verbose=False):
    X = X.copy(); L = L.copy(); N = len(X)
    for it in range(steps):
        P = near_pairs(X, L, cut); nv = 3 * N + 6
        A = []; b = []
        for i, j, r in P:
            row = np.zeros(nv)
            row[3 * j:3 * j + 3] += r; row[3 * i:3 * i + 3] -= r
            for k, (a, c) in enumerate(EPS_IDX):
                row[3 * N + k] += r[a] * r[c] * (1 if a == c else 2)
            A.append(-row); b.append(-(1 - r @ r) / 2)
        c = np.zeros(nv); c[3 * N:3 * N + 3] = 1
        bounds = [(-D, D)] * (3 * N) + [(-E, E)] * 6
        for k in range(3): bounds[k] = (0, 0)
        res = linprog(c, A_ub=np.array(A), b_ub=b, bounds=bounds, method="highs")
        if res.status != 0: print("LP fail", res.message); break
        v = res.x; dx = v[:3 * N].reshape(N, 3); e = np.zeros((3, 3))
        for k, (a, cc) in enumerate(EPS_IDX): e[a, cc] = e[cc, a] = v[3 * N + k]
        M = np.eye(3) + e
        Xn = X @ M + dx; Ln = L @ M
        # linearization is conservative for the true constraint only to 2nd order: rescale up if overlap
        md = mindist(Xn, Ln)
        if md < 1: Xn *= 1 / md; Ln *= 1 / md
        gain = abs(np.linalg.det(L)) / abs(np.linalg.det(Ln))
        X, L = Xn, Ln
        if verbose and it % 10 == 0:
            print(f"  it {it} density {N*np.pi/6/abs(np.linalg.det(L)):.5f} gain {gain-1:.2e}")
        if gain - 1 < tol:
            D *= 0.5; E *= 0.5
            if D < 1e-6: break
    return X, L
