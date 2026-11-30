"""Rigorous existence (Krawczyk) of an exactly tangent (3,3) interface state near the numerical one.
Unknowns: G1 spheres 1..20 (sphere 0 at origin), G2 translation t (G2 = exact rotated FCC template), L3.
Equations: the 66 contacts not internal to G2.  Then: interval check that all other pairs are >= 1 apart."""
import pickle, itertools, mpmath as mp
from mpmath import iv
DPS = 120; mp.mp.dps = 300; iv.dps = DPS
Xs, L3s, C = pickle.load(open("hp_3.pkl", "rb")); tmpl = pickle.load(open("g2_template.pkl", "rb"))
Cr = [c for c in C if not (c[0] >= 21 and c[1] >= 21)]

def consts(ctx):
    s3 = ctx.sqrt(3); c, s = ctx.mpf(13) / 14, 3 * s3 / 14
    Ra1 = [c, s]; Ra2 = [c / 2 - s * s3 / 2, s / 2 + c * s3 / 2]; h = ctx.sqrt(ctx.mpf(2) / 3)
    B = [[ctx.mpf(2), s3, ctx.mpf(0)], [ctx.mpf(-1) / 2, 3 * s3 / 2, ctx.mpf(0)]]
    T = {k: [(u * Ra1[0] + v * Ra2[0]) / 3, (u * Ra1[1] + v * Ra2[1]) / 3, z * h] for k, (u, v, z) in tmpl.items()}
    return B, T

def positions(ctx, x, T):
    P = [[ctx.mpf(0)] * 3] + [x[3 * (i - 1):3 * i] for i in range(1, 21)]
    t = x[60:63]
    for k in range(21, 42): P.append([t[a] + T[k][a] for a in range(3)])
    return P, x[63:66]

def var_index(i):                     # (column offset or None, is_G2)
    if i == 0: return None
    if i <= 20: return 3 * (i - 1)
    return 60

def F_and_J(ctx, x, B, T, cl):
    P, L3 = positions(ctx, x, T); F = []; J = []
    for (i, j, n) in cl:
        r = [P[j][a] - P[i][a] + n[0] * B[0][a] + n[1] * B[1][a] + n[2] * L3[a] for a in range(3)]
        F.append(r[0] ** 2 + r[1] ** 2 + r[2] ** 2 - 1)
        row = [ctx.mpf(0)] * 66
        for a in range(3):
            cj, ci = var_index(j), var_index(i)
            if cj is not None: row[cj + a] += 2 * r[a]
            if ci is not None: row[ci + a] -= 2 * r[a]
            if n[2]: row[63 + a] += 2 * n[2] * r[a]
        J.append(row)
    return F, J

# midpoint
X = [[mp.mpf(v) for v in x] for x in Xs]; L3m = [mp.mpf(v) for v in L3s]
xm = [v for i in range(1, 21) for v in X[i]] + X[21][:] + L3m
mp.mp.dps = DPS
xm = [mp.mpf(v) for v in xm]
Bm, Tm = consts(mp)
Fm, Jm = F_and_J(mp, xm, Bm, Tm, Cr)
print("point residual", mp.nstr(max(abs(f) for f in Fm), 3))
Y = mp.inverse(mp.matrix(Jm))
# interval part
Bi, Ti = consts(iv)
r = mp.mpf(10) ** -60
xi_mid = [iv.mpf(v) for v in xm]
Xbox = [iv.mpf([v - r, v + r]) for v in xm]
Fi, _ = F_and_J(iv, xi_mid, Bi, Ti, Cr)
_, JX = F_and_J(iv, Xbox, Bi, Ti, Cr)
n = 66
Yi = [[iv.mpf(Y[a, b]) for b in range(n)] for a in range(n)]
YF = [iv.fsum(Yi[a][b] * Fi[b] for b in range(n)) for a in range(n)] if hasattr(iv, "fsum") else None
YF = [sum((Yi[a][b] * Fi[b] for b in range(n)), iv.mpf(0)) for a in range(n)]
dX = [iv.mpf([-r, r])] * n
M = [[(iv.mpf(1) if a == b else iv.mpf(0)) - sum((Yi[a][k] * JX[k][b] for k in range(n)), iv.mpf(0)) for b in range(n)] for a in range(n)]
K = [xi_mid[a] - YF[a] + sum((M[a][b] * dX[b] for b in range(n)), iv.mpf(0)) for a in range(n)]
inside = all(K[a].a > Xbox[a].a and K[a].b < Xbox[a].b for a in range(n))
print("Krawczyk K ⊂ int X:", inside, " max |K-x|:", mp.nstr(max(max(abs(K[a].a - xm[a]), abs(K[a].b - xm[a])) for a in range(n)), 3), " box radius", mp.nstr(r, 3))
pickle.dump(([str(v) for v in xm], str(r)), open("cert_box.pkl", "wb"))

# all other pairs: distance >= 1 over the box (G2-internal contacts are exact by FCC geometry: check they contain 1)
P, L3 = positions(iv, Xbox, Ti)
Lr = [Bi[0], Bi[1], L3]; minother = None; bad = 0; g2ok = True
cset = set((i, j, nn) for (i, j, nn) in C)
for i in range(42):
    for j in range(i, 42):
        for nn in itertools.product(range(-2, 3), repeat=3):
            if i == j and nn <= (0, 0, 0): continue
            rr = [P[j][a] - P[i][a] + nn[0] * Lr[0][a] + nn[1] * Lr[1][a] + nn[2] * Lr[2][a] for a in range(3)]
            d2 = rr[0] ** 2 + rr[1] ** 2 + rr[2] ** 2
            if d2.a > 4: continue
            if (i, j, nn) in cset:
                if i >= 21 and j >= 21 and not (d2.a <= 1 <= d2.b): g2ok = False
                continue
            if d2.a <= 1: bad += 1
            m = d2.a - 1; minother = m if minother is None or m < minother else minother
print("non-contact pairs with possible overlap:", bad, " min (d^2-1) lower bound:", mp.nstr(minother, 5), " G2 internal exact:", g2ok)
