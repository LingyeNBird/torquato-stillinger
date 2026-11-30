"""Refine the interface shift of the Σ7 twist bicrystal to an exact local minimum of the gap (minimax),
where >=3 cross contacts tie, then test strict jamming with rattler removal."""
import numpy as np, itertools, sys
from scipy.optimize import linprog
import sigma7_twist3d as T
from jam3d import jam_test, max_hole, contacts

inv = np.linalg.inv(T.Bc)
def pairs_terms(P, Q, s, dz):
    """list of (r_inplane) for in-plane separations < 1 between P (below) and Q+s (above, extra height dz)."""
    out = []
    for p in P:
        for q in Q:
            d = q + s - p; f = d @ inv; f -= np.round(f)
            for n in itertools.product([-2, -1, 0, 1, 2], repeat=2):
                dd = (f + np.array(n)) @ T.Bc
                if dd @ dd < 1.2: out.append((dd, dz))
    return out

def gap_fn(lays_lo, lays_hi, s):
    g = 0
    for a, P in enumerate(lays_lo[::-1][:2]):
        for b, Q in enumerate(lays_hi[:2]):
            dz = (a + b) * T.h
            for dd, _ in pairs_terms(P, Q, s, 0):
                r2 = dd @ dd
                if r2 < 1: g = max(g, np.sqrt(1 - r2) - dz)
    return g

def refine(lo, hi, s0, iters=60):
    """SLP on (s, g): min g s.t. |dd(s)|^2 + (g+dz)^2 >= 1 linearized; trust region."""
    s = s0.copy(); g = gap_fn(lo, hi, s); D = 0.05
    for _ in range(iters):
        A = []; b = []
        for a, P in enumerate(lo[::-1][:2]):
            for bb, Q in enumerate(hi[:2]):
                dz = (a + bb) * T.h
                for dd, _ in pairs_terms(P, Q, s, 0):
                    # f(s,g) = |dd|^2 + (g+dz)^2 >= 1 ; grad wrt s = 2dd, wrt g = 2(g+dz)
                    f0 = dd @ dd + (g + dz) ** 2
                    A.append([-2 * dd[0], -2 * dd[1], -2 * (g + dz)]); b.append(f0 - 1)
        res = linprog([0, 0, 1], A_ub=A, b_ub=b, bounds=[(-D, D)] * 3, method="highs")
        ds = res.x[:2]; s_new = s + ds; g_new = gap_fn(lo, hi, s_new)
        if g_new < g - 1e-14: s, g = s_new, g_new
        else: D *= 0.5
        if D < 1e-13: break
    return s, g

def build_refined(N1, N2, grid=24):
    G1 = [T.layer(T.offs[k % 3]) for k in range(N1)]
    G2r = [T.layer(T.offs[k % 3], rot=True) for k in range(N2)]
    best = []
    for u, v in itertools.product(range(grid), repeat=2):
        s = (u / grid) * T.b1 + (v / grid) * T.b2
        best.append((gap_fn(G1, G2r, s), s))
    best.sort(key=lambda t: t[0])
    s1, g1 = min((refine(G1, G2r, s) for _, s in best[:6]), key=lambda t: t[1])
    G2 = [P + s1 for P in G2r]
    best = []
    for u, v in itertools.product(range(grid), repeat=2):
        c = (u / grid) * T.b1 + (v / grid) * T.b2
        best.append((gap_fn(G2, G1, c), c))
    best.sort(key=lambda t: t[0])
    c2, g2 = min((refine(G2, G1, c) for _, c in best[:6]), key=lambda t: t[1])
    X = []; z = 0
    for P in G1: X += [[p[0], p[1], z] for p in P]; z += T.h
    z += g1 - T.h
    for P in G2: X += [[p[0], p[1], z] for p in P]; z += T.h
    H = z - T.h + g2
    L = np.array([[T.b1[0], T.b1[1], 0], [T.b2[0], T.b2[1], 0], [c2[0], c2[1], H]])
    return np.array(X), L, g1, g2

def strip_rattlers(X, L, tol):
    keep = np.arange(len(X))
    while True:
        C = contacts(X[keep], L, tol)
        deg = np.bincount([i for i, _, _ in C] + [j for _, j, _ in C], minlength=len(keep))
        bad = deg < 4
        if not bad.any(): return keep
        keep = keep[~bad]

if __name__ == "__main__":
    for N1, N2 in [(3, 3), (3, 4), (4, 6), (5, 7)]:
        X, L, g1, g2 = build_refined(N1, N2)
        dens = len(X) * np.pi / 6 / abs(np.linalg.det(L))
        keep = strip_rattlers(X, L, 1e-8)
        w, nc, deg = jam_test(X[keep], L, tol=1e-8)
        print(f"N1={N1} N2={N2} g1={g1:.6f} g2={g2:.6f} density {dens:.5f} rattlers {len(X)-len(keep)} "
              f"contacts {nc} mindeg {deg.min()} max motion {w:.3g} hole {max_hole(X, L):.4f}", flush=True)

def local_rattlers(X, L, tol):
    """iteratively remove spheres whose contact normals do not positively span R^3 (can move freely to 1st order)."""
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
        if not bad.any(): return keep
        keep = keep[~bad]

def report(N1, N2):
    X, L, g1, g2 = build_refined(N1, N2)
    keep = local_rattlers(X, L, 1e-8)
    if len(keep) == 0: print(N1, N2, "everything rattles"); return
    w, nc, deg = jam_test(X[keep], L, tol=1e-8)
    print(f"N1={N1} N2={N2} backbone {len(keep)}/{len(X)} contacts {nc} max motion {w:.3g}", flush=True)
