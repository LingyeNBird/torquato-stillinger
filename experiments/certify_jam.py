"""Rigorous strict-jamming certificate for the exact (3,3) state (inside the Krawczyk box).
Cone {v=(dx_1..dx_41, eps) : r_k.(dx_j-dx_i+eps r_k) >= 0, -tr eps >= 0} is {0}
 <= A' injective and  exists y>0 with A'^T y = 0  (then y^T A'v = 0 forces A'v = 0, so v = 0)."""
import pickle, numpy as np, mpmath as mp
from mpmath import iv
from scipy.optimize import linprog
from scipy.linalg import qr
import certify as Cf            # re-runs Krawczyk (7 s) and gives Xbox, positions, constants
iv.dps = 120; mp.mp.dps = 120
EPS = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
P, L3 = Cf.positions(iv, Cf.Xbox, Cf.Ti); Lr = [Cf.Bi[0], Cf.Bi[1], L3]
nv = 3 * 41 + 6
def rows_for(ctx_zero, Pp, Ll):
    R = []
    for (i, j, n) in Cf.C:
        r = [Pp[j][a] - Pp[i][a] + n[0] * Ll[0][a] + n[1] * Ll[1][a] + n[2] * Ll[2][a] for a in range(3)]
        row = [ctx_zero] * nv
        for a in range(3):
            if j: row[3 * (j - 1) + a] = row[3 * (j - 1) + a] + r[a]
            if i: row[3 * (i - 1) + a] = row[3 * (i - 1) + a] - r[a]
        for k, (a, b) in enumerate(EPS): row[123 + k] = r[a] * r[b] * (1 if a == b else 2)
        R.append(row)
    tr = [ctx_zero] * nv
    for k in range(3): tr[123 + k] = ctx_zero - 1
    R.append(tr); return R
Ai = rows_for(iv.mpf(0), P, Lr)                                  # interval A' (172 x 129)
Af = np.array([[float(mp.mpf(x.mid)) for x in row] for row in Ai])
m = len(Ai); print("A' shape", Af.shape, "float rank", np.linalg.matrix_rank(Af))
# float: positive self-stress with margin
res = linprog(np.zeros(m), A_eq=Af.T, b_eq=np.zeros(nv), bounds=[(1, None)] * m, method="highs")
print("LP for y>=1:", res.status, res.message)
y0 = res.x
# basis rows: QR with pivoting on A'^T
_, _, piv = qr(Af.T, pivoting=True); Bset = sorted(piv[:nv]); Nset = [k for k in range(m) if k not in set(Bset)]
print("basis cond", np.linalg.cond(Af[Bset]))
# exact y_N := rationals near y0 ; solve A_B^T y_B = -A_N^T y_N rigorously (Krawczyk for linear systems)
yN = [iv.mpf(mp.mpf(round(y0[k] * 2**20)) / 2**20) for k in Nset]
AB = [[Ai[Bset[r]][c] for r in range(nv)] for c in range(nv)]  # A_B^T  (nv x nv)
rhs = [-sum((Ai[Nset[r]][c] * yN[r] for r in range(len(Nset))), iv.mpf(0)) for c in range(nv)]
ABm = mp.matrix([[mp.mpf(x.mid) for x in row] for row in AB]); Rm = mp.inverse(ABm)
xt = Rm * mp.matrix([mp.mpf(x.mid) for x in rhs])
Ri = [[iv.mpf(Rm[a, b]) for b in range(nv)] for a in range(nv)]
xti = [iv.mpf(xt[a]) for a in range(nv)]
resid = [sum((AB[a][b] * xti[b] for b in range(nv)), iv.mpf(0)) - rhs[a] for a in range(nv)]
rho = mp.mpf(10) ** -40; dX = [iv.mpf([-rho, rho])] * nv
RA = [[(iv.mpf(1) if a == b else iv.mpf(0)) - sum((Ri[a][k] * AB[k][b] for k in range(nv)), iv.mpf(0)) for b in range(nv)] for a in range(nv)]
K = [xti[a] - sum((Ri[a][b] * resid[b] for b in range(nv)), iv.mpf(0)) + sum((RA[a][b] * dX[b] for b in range(nv)), iv.mpf(0)) for a in range(nv)]
ok = all(K[a].a > xti[a].a - rho and K[a].b < xti[a].b + rho for a in range(nv))
print("linear Krawczyk inclusion (=> A_B^T regular, so A' injective):", ok)
yB_lo = min(K[a].a for a in range(nv)); print("min y_B lower bound:", mp.nstr(yB_lo, 6), " min y_N:", mp.nstr(min(y.a for y in yN), 6))
print("STRICTLY JAMMED (certified):", bool(ok and yB_lo > 0 and min(y.a for y in yN) > 0))
