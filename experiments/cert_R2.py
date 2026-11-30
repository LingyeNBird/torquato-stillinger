"""R2: rigorous layer-compatible isotropic positive self-stress on the (3,5) block (middle layer 2)."""
from certify_all import *
P, L, lab = block_seq([5]); N = len(P); C, gap = contacts_and_gap(P, L)
A = jam_matrix(C, N)                                     # (m x nv) interval, rows: contacts + tr row
m, nv = len(A), len(A[0])
lay = lambda k: lab[k][2] if lab[k][1] == "G2" else None
def cls(a, b): return [k for k, (i, j, nn, r) in enumerate(C) if lay(i) is not None and lay(j) is not None and {lay(i), lay(j)} == {a, b}]
lo, hi, in2 = cls(1, 2), cls(2, 3), cls(2, 2)
Pf = np.array([[mid(v) for v in p] for p in P]); Lf = np.array([[mid(v) for v in r] for r in L])
tauf = np.array([mid(v) for v in tau]); Bf = Lf[:2]; Lp = np.vstack([Bf, [0, 0, 1]]); Lpi = np.linalg.inv(Lp)
def low(k):
    i, j, nn, r = C[k]; rf = np.array([mid(v) for v in r])
    return (Pf[i], rf) if rf[2] > 0 else (Pf[j] + np.array(nn) @ Lf, -rf)
pairs_ = []
for a in lo:
    pa, ra = low(a)
    for b in hi:
        pb, rb = low(b); f = (pb - pa - tauf) @ Lpi; f[:2] -= np.round(f[:2])
        if np.allclose(ra, rb, atol=1e-9) and np.linalg.norm(f @ Lp) < 1e-8: pairs_.append((a, b)); break
assert len(pairs_) == 21
# equality system E y = 0  (interval rows)
E = [[A[k][col] for k in range(m)] for col in range(nv)]                       # A'^T
for a, b in pairs_:
    row = [iv.mpf(0)] * m; row[a] = iv.mpf(1); row[b] = iv.mpf(-1); E.append(row)
idx = set(in2 + hi)
def S(a, b): return [C[k][3][a] * C[k][3][b] if k in idx else iv.mpf(0) for k in range(m - 1)] + [iv.mpf(0)]
trS = [ (x + y + z) / 3 for x, y, z in zip(S(0, 0), S(1, 1), S(2, 2))]
for (a, b) in [(0, 0), (1, 1), (0, 1), (0, 2), (1, 2)]:
    Sab = S(a, b); E.append([Sab[k] - (trS[k] if a == b else 0) for k in range(m)])
Ef = np.array([[mid(x) for x in row] for row in E])
sv = np.linalg.svd(Ef, compute_uv=False); rk = (sv > 1e-9 * sv[0]).sum()
print("E shape", Ef.shape, "rank", rk, "smallest svs", sv[rk - 2:rk + 2] if rk + 2 <= len(sv) else sv[-4:])
rk = lambda M: (lambda s: (s > 1e-9 * s[0]).sum())(np.linalg.svd(M, compute_uv=False))
print("rank A'^T only:", rk(Ef[:nv]), " +matching:", rk(Ef[:nv + 21]), " +iso:", rk(Ef))
print("rank A' (injectivity):", rk(Ef[:nv].T), "of", nv)
# drop iso (0,2),(1,2) rows (last two) and 3 matching rows with linearly independent r
dirs = {}
for t_, (a, b) in enumerate(pairs_):
    ra = tuple(np.round(low(a)[1], 6)); dirs.setdefault(ra, t_)
drop_match = list(dirs.values())[:3]
Rm3 = np.array([low(pairs_[t_][0])[1] for t_ in drop_match]); print("dropped matching dirs det", np.linalg.det(Rm3))
keep_rows = list(range(nv)) + [nv + t_ for t_ in range(21) if t_ not in drop_match] + [nv + 21, nv + 22, nv + 23]
Er = [E[k] for k in keep_rows]; Erf = Ef[keep_rows]; print("reduced rows", len(Er), "rank", rk(Erf))
res = linprog(np.zeros(m), A_eq=Ef, b_eq=np.zeros(len(Ef)), bounds=[(1, None)] * m, method="highs")
print("float LP:", res.message); y0 = res.x
_, _, piv = qr(Erf, pivoting=True); Bc = sorted(piv[:len(Er)]); Nc = [k for k in range(m) if k not in set(Bc)]
print("basis cond", np.linalg.cond(Erf[:, Bc]))
yN = [iv.mpf(mp.mpf(int(round(y0[k] * 2**20))) / 2**20) for k in Nc]
AB = [[row[k] for k in Bc] for row in Er]
rhs = [-sum((row[Nc[t_]] * yN[t_] for t_ in range(len(Nc))), iv.mpf(0)) for row in Er]
t = time.time(); yB = iv_solve(AB, rhs); print("interval solve", "OK" if yB else "FAILED", f"{time.time()-t:.0f}s")
if yB:
    lo_ = min(mp.mpf(v.a) for v in yB); print("min y_B >=", mp.nstr(lo_, 8), " min y_N =", mp.nstr(min(mp.mpf(v.a) for v in yN), 8))
    print("R2 CERTIFIED:", lo_ > 0)
    # store the stress as intervals
    y = [None] * m
    for t_, k in enumerate(Bc): y[k] = yB[t_]
    for t_, k in enumerate(Nc): y[k] = yN[t_]
    pickle.dump([(str(v.a), str(v.b)) for v in y], open("stress_35.pkl", "wb"))
