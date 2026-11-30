"""High-precision Gauss–Newton on the contact equations |r_k|^2 = 1 of the jammed (3,n) state.
Unknowns: positions X (sphere 0 fixed) and third cell vector L3; L1, L2 = exact CSL cell."""
import numpy as np, itertools, sys, mpmath as mp
from glue import canon
import fastjam as F

def contact_list(X, L, tol=1e-8):
    """contacts with explicit integer image vectors n: r = X[j]-X[i]+n@L"""
    inv = np.linalg.inv(L); out = []
    for i in range(len(X)):
        for j in range(i, len(X)):
            d = X[j] - X[i]; f = d @ inv; m0 = -np.round(f)
            for n in itertools.product([-1, 0, 1], repeat=3):
                n = m0 + np.array(n)
                if i == j and tuple(n) <= (0, 0, 0): continue
                r = d + n @ L
                if abs(np.linalg.norm(r) - 1) < tol: out.append((i, j, tuple(int(a) for a in n)))
    return out

def setup(n):
    X, L = canon(n); X = X - X[0]
    C = contact_list(X, L)
    return X, L, C

def residual_jac(X, L3, C, B, lib):
    N = len(X); F_ = []; rows = []
    for (i, j, n) in C:
        r = [X[j][a] - X[i][a] + n[0] * B[0][a] + n[1] * B[1][a] + n[2] * L3[a] for a in range(3)]
        F_.append(sum(x * x for x in r) - 1)
        g = {}
        for a in range(3):
            if j != 0: g[3 * j + a] = g.get(3 * j + a, 0) + 2 * r[a]
            if i != 0: g[3 * i + a] = g.get(3 * i + a, 0) - 2 * r[a]
            if n[2]: g[3 * N + a] = g.get(3 * N + a, 0) + 2 * n[2] * r[a]
        rows.append(g)
    return F_, rows

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    X, L, C = setup(n); N = len(X)
    print("spheres", N, "contacts", len(C))
    # float rank check
    Fv, rows = residual_jac(X, L[2], C, L[:2], np)
    J = np.zeros((len(C), 3 * N + 3))
    for k, g in enumerate(rows):
        for c, v in g.items(): J[k, c] = v
    J = J[:, [c for c in range(3 * N + 3) if c >= 3]]
    sv = np.linalg.svd(J, compute_uv=False)
    print("float residual max", max(abs(f) for f in Fv), "J shape", J.shape, "rank", (sv > 1e-8 * sv[0]).sum(),
          "smallest sv", sv[-5:])

def newton_mp(n, dps=80, iters=8):
    mp.mp.dps = dps
    X, L, C = setup(n); N = len(X)
    s3 = mp.sqrt(3)
    B = [[mp.mpf(2), s3, mp.mpf(0)], [mp.mpf(-1) / 2, 3 * s3 / 2, mp.mpf(0)]]
    Xm = [[mp.mpf(float(v)) for v in x] for x in X]; L3 = [mp.mpf(float(v)) for v in L[2]]
    cols = list(range(3, 3 * N + 3))
    for it in range(iters):
        Fv, rows = residual_jac(Xm, L3, C, B, mp)
        res = max(abs(f) for f in Fv); print(f"  it {it} max residual {mp.nstr(res, 5)}", flush=True)
        if res < mp.mpf(10) ** (-dps + 10): break
        J = mp.zeros(len(C), len(cols))
        for k, g in enumerate(rows):
            for c, v in g.items(): J[k, c - 3] = v
        Jt = J.T; dx = mp.lu_solve(Jt * J, Jt * mp.matrix([-f for f in Fv]))
        for c in range(len(cols)):
            v = cols[c]
            if v < 3 * N: Xm[v // 3][v % 3] += dx[c]
            else: L3[v - 3 * N] += dx[c]
    return Xm, L3, C, max(abs(f) for f in Fv)

if __name__ == "__main__" and len(sys.argv) > 2:
    Xm, L3, C, res = newton_mp(int(sys.argv[1]), dps=int(sys.argv[2]))
    import pickle; pickle.dump(([[str(v) for v in x] for x in Xm], [str(v) for v in L3], C), open(f"hp_{sys.argv[1]}.pkl", "wb"))
