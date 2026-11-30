"""R2b: rigorous joint positive self-stress on blocks (3,3),(3,4),(3,5) with identical forces on all G1-touching contacts
(=> any sequence over n_k >= 3 glues), (3,5) layer-compatible + isotropic. Dropped rows are exact identities:
 (a) G1 equilibrium rows of blocks 3,4 = those of block 5 (all G1 contacts shared);
 (b) one G2 sphere per block 3,4: total-force identity (sum of all balances vanishes identically);
 (c) 3 matching rows (layer-2 equilibrium, as in R2);
 (d) eps xz,yz rows of blocks 3,4: virial_az = H * traction_a, traction through a cut just below G1 uses shared forces."""
import runpy
from certify_all import *
g = runpy.run_path("stress_joint.py", run_name="__main__")
D, sizes, off, pairs_, M = g["D"], g["sizes"], g["off"], g["pairs_"], g["M"]
var = pickle.load(open("joint_var.pkl", "rb")); nvar = max(var.values()) + 1
labels = []; rows = []
def addrow(entries, label):          # entries: dict global-col -> interval
    r = {}
    for c, v in entries.items(): r[var[c]] = r.get(var[c], iv.mpf(0)) + v
    rows.append(r); labels.append(label)
for n in [3, 4, 5]:
    A = D[n]["A"]; N = D[n]["N"]; lab = D[n]["lab"]; m = len(A)
    for c in range(len(A[0])):
        lbl = (n, lab[c // 3 + 1][1], c // 3 + 1, c % 3) if c < 3 * (N - 1) else (n, "eps", c - 3 * (N - 1))
        addrow({off[n] + k: A[k][c] for k in range(m) if not (A[k][c].a == 0 and A[k][c].b == 0)}, lbl)
for t_, (a, b) in enumerate(pairs_): addrow({off[5] + a: iv.mpf(1), off[5] + b: iv.mpf(-1)}, ("compat", t_))
C5 = D[5]["C"]; lay = lambda k: D[5]["lab"][k][2] if D[5]["lab"][k][1] == "G2" else None
idx = [k for k, (i, j, nn, r) in enumerate(C5) if lay(i) is not None and lay(j) is not None and ({lay(i), lay(j)} in ({2}, {2, 3}))]
for (a, b) in [(0, 0), (1, 1), (0, 1)]:
    e = {}
    for k in idx:
        r = C5[k][3]; v = r[a] * r[b] - ((r[0] ** 2 + r[1] ** 2 + r[2] ** 2) / 3 if a == b else 0)
        e[off[5] + k] = v
    addrow(e, ("iso", a, b))
# drop rows
Pf5 = None
low_dirs = {}
for t_, (a, b) in enumerate(pairs_):
    r = C5[a][3]; rf = tuple(np.round([abs(mid(v)) for v in r], 6)); low_dirs.setdefault(rf, t_)
drop_compat = set(list(low_dirs.values())[:3])
first_G2 = {3: None, 4: None}
drop = set()
for k, l in enumerate(labels):
    if l[0] in (3, 4) and l[1] == "G1": drop.add(k)                                        # (a)
    if l[0] in (3, 4) and l[1] == "G2" and (first_G2[l[0]] in (None, l[2])):               # (b)
        first_G2[l[0]] = l[2]; drop.add(k)
    if l[0] == "compat" and l[1] in drop_compat: drop.add(k)                               # (c)
    if l[0] in (3, 4) and l[1] == "eps" and l[2] in (4, 5): drop.add(k)                    # (d)
keep = [k for k in range(len(rows)) if k not in drop]
print("rows", len(rows), "dropped", len(drop), "kept", len(keep), "unknowns", nvar)
Ef = np.zeros((len(keep), nvar))
for t_, k in enumerate(keep):
    for c, v in rows[k].items(): Ef[t_, c] = mid(v)
s = np.linalg.svd(Ef, compute_uv=False); print("kept rank", (s > 1e-9 * s[0]).sum())
res = linprog(np.zeros(nvar), A_eq=Ef, b_eq=np.zeros(len(Ef)), bounds=[(1e-3, None)] * nvar, method="highs-ds")
print("LP:", res.status); y0 = res.x / 1e-3
_, _, piv = qr(Ef, pivoting=True); Bc = sorted(piv[:len(keep)]); Nc = [c for c in range(nvar) if c not in set(Bc)]
print("basis cond %.3g" % np.linalg.cond(Ef[:, Bc]))
yN = {c: iv.mpf(mp.mpf(int(round(y0[c] * 2**10))) / 2**10) for c in Nc}
AB = [[rows[k].get(c, iv.mpf(0)) for c in Bc] for k in keep]
rhs = [-sum((v * yN[c] for c, v in rows[k].items() if c in yN), iv.mpf(0)) for k in keep]
t = time.time(); yB = iv_solve(AB, rhs); print("interval solve:", "OK" if yB else "FAILED", f"({time.time()-t:.0f}s)")
if yB:
    lo_ = min(mp.mpf(v.a) for v in yB); print("min y_B >=", mp.nstr(lo_, 6), " min y_N =", mp.nstr(min(mp.mpf(v.a) for v in yN.values()), 6))
    print("R2b CERTIFIED:", lo_ > 0)
