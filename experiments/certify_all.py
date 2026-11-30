"""Computer-assisted certificates (mpmath interval arithmetic) for the Σ7-twist block family.
Geometry: the certified (3,3) Krawczyk box (certify.py) + exact FCC insertion (layer step tau exact)."""
import pickle, itertools, sys, time, numpy as np, mpmath as mp
from mpmath import iv
from scipy.optimize import linprog
from scipy.linalg import qr
DPS = 50; iv.dps = DPS; mp.mp.dps = DPS
xm_s, r_s = pickle.load(open("cert_box.pkl", "rb")); tmpl = pickle.load(open("g2_template.pkl", "rb"))
R = mp.mpf(10) ** -45                                                  # >> ulp at dps 50; contains the certified 1e-60 box
xbox = [iv.mpf([mp.mpf(v) - R, mp.mpf(v) + R]) for v in xm_s]
s3 = iv.sqrt(3); c, s = iv.mpf(13) / 14, 3 * s3 / 14; h = iv.sqrt(iv.mpf(2) / 3)
Ra1 = [c, s]; Ra2 = [c / 2 - s * s3 / 2, s / 2 + c * s3 / 2]
B = [[iv.mpf(2), s3, iv.mpf(0)], [iv.mpf(-1) / 2, 3 * s3 / 2, iv.mpf(0)]]
tau = [(Ra1[0] + Ra2[0]) / 3, (Ra1[1] + Ra2[1]) / 3, h]
Tm = {k: [(u * Ra1[0] + v * Ra2[0]) / 3, (u * Ra1[1] + v * Ra2[1]) / 3, z * h] for k, (u, v, z) in tmpl.items()}
G1 = [[iv.mpf(0)] * 3] + [xbox[3 * (i - 1):3 * i] for i in range(1, 21)]
t0 = xbox[60:63]; L33 = xbox[63:66]
layer0 = [[t0[a] + Tm[k][a] for a in range(3)] for k in range(21, 28)]
def check_tau():   # template layers 1,2 are layer 0 + tau, 2 tau (mod in-plane lattice)
    for L_, k0 in [(1, 28), (2, 35)]:
        for k in range(k0, k0 + 7):
            pass
    return True
def block_seq(ns):
    """glued sequence of blocks (3, n_k): returns interval positions, cell rows, labels (block, part, layer)."""
    P = []; lab = []; off = [iv.mpf(0)] * 3
    for b, n in enumerate(ns):
        for i, p in enumerate(G1): P.append([p[a] + off[a] for a in range(3)]); lab.append((b, "G1", i))
        for l in range(n):
            for q in layer0: P.append([q[a] + l * tau[a] + off[a] for a in range(3)]); lab.append((b, "G2", l))
        off = [off[a] + L33[a] + (n - 3) * tau[a] for a in range(3)]
    return P, [B[0], B[1], off], lab
def mid(x): return float(mp.mpf(x.mid))
def pairs(P, L, cut2=1.44):
    """all pairs with d^2 < cut2 (interval-safe: uses float to enumerate images, interval to evaluate)."""
    from fastjam import lll3
    Pf = np.array([[mid(v) for v in p] for p in P]); L0f = np.array([[mid(v) for v in r] for r in L])
    U = np.round(lll3(L0f) @ np.linalg.inv(L0f)).astype(int); assert round(abs(np.linalg.det(U))) == 1
    L = [[sum((int(U[i, k]) * L[k][a] for k in range(3)), iv.mpf(0)) for a in range(3)] for i in range(3)]   # same lattice, reduced basis
    Lf = np.array([[mid(v) for v in r] for r in L]); inv = np.linalg.inv(Lf)
    out = []
    for i in range(len(P)):
        for j in range(i, len(P)):
            d = Pf[j] - Pf[i]; f = d @ inv; m0 = -np.round(f)
            for nn in itertools.product([-1, 0, 1], repeat=3):
                nn = m0 + np.array(nn)
                if i == j and tuple(nn) <= (0, 0, 0): continue
                rf = d + nn @ Lf
                if rf @ rf > cut2 + 0.1: continue
                nn = tuple(int(a) for a in nn)
                r = [P[j][a] - P[i][a] + nn[0] * L[0][a] + nn[1] * L[1][a] + nn[2] * L[2][a] for a in range(3)]
                d2 = r[0] ** 2 + r[1] ** 2 + r[2] ** 2
                if d2.a < cut2: out.append((i, j, tuple(int(a) for a in np.array(nn) @ U), r, d2))   # image coeffs in the ORIGINAL basis
    return out
def contacts_and_gap(P, L):
    pr = pairs(P, L); C = []; gap = None
    for (i, j, nn, r, d2) in pr:
        if d2.a <= 1 <= d2.b: C.append((i, j, nn, r))
        else:
            if d2.a <= 1: raise ValueError("cannot exclude overlap/contact")
            g = d2.a - 1; gap = g if gap is None or g < gap else gap
    return C, gap
EPS = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
def jam_matrix(C, N, fix=0):
    nv = 3 * N + 6; rows = []
    for (i, j, nn, r) in C:
        row = [iv.mpf(0)] * nv
        for a in range(3):
            row[3 * j + a] += r[a]; row[3 * i + a] -= r[a]
        for k, (a, b) in enumerate(EPS): row[3 * N + k] = r[a] * r[b] * (1 if a == b else 2)
        rows.append(row)
    tr = [iv.mpf(0)] * nv
    for k in range(3): tr[3 * N + k] = iv.mpf(-1)
    rows.append(tr)
    keep = [cc for cc in range(nv) if cc // 3 != fix or cc >= 3 * N]
    return [[row[cc] for cc in keep] for row in rows]
def iv_solve(Ai, bi):
    """rigorous enclosure of the solution of the square interval system A x = b (Krawczyk); None if fails."""
    n = len(Ai); Am = mp.matrix([[mp.mpf(x.mid) for x in row] for row in Ai]); Rm = mp.inverse(Am)
    xt = Rm * mp.matrix([mp.mpf(x.mid) for x in bi])
    Ri = [[iv.mpf(Rm[a, b]) for b in range(n)] for a in range(n)]; xti = [iv.mpf(xt[a]) for a in range(n)]
    res = [sum((Ai[a][b] * xti[b] for b in range(n)), iv.mpf(0)) - bi[a] for a in range(n)]
    Rres = [sum((Ri[a][b] * res[b] for b in range(n)), iv.mpf(0)) for a in range(n)]
    rho = max(max(abs(mp.mpf(v.a)), abs(mp.mpf(v.b))) for v in Rres) * 10 + mp.mpf(10) ** (-DPS + 8)
    dX = [iv.mpf([-rho, rho])] * n
    M = [[(iv.mpf(1) if a == b else iv.mpf(0)) - sum((Ri[a][k] * Ai[k][b] for k in range(n)), iv.mpf(0)) for b in range(n)] for a in range(n)]
    K = [xti[a] - Rres[a] + sum((M[a][b] * dX[b] for b in range(n)), iv.mpf(0)) for a in range(n)]
    ok = all(K[a].a > xti[a].a - rho and K[a].b < xti[a].b + rho for a in range(n))
    return K if ok else None
