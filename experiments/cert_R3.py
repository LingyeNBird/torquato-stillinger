"""R3: rigidity of the open interface piece (2 G2 layers + G1 + 2 G2 layers) and of a 3-layer FCC window,
both in-plane periodic with the exact CSL cell, open in z: rank of the flex matrix >= nv - 5 (interval-certified).
The 5 kernel vectors (3 translations, 2 rotations about in-plane axes) are exact, so the kernel is exactly these."""
from certify_all import *
P5, L5, lab5 = block_seq([5])
def sel(pred): return [P5[k] for k in range(len(P5)) if pred(lab5[k])]
L3v = L5[2]
top = [[p[a] - L3v[a] for a in range(3)] for p in sel(lambda l: l[1] == "G2" and l[2] in (3, 4))]
piece = top + sel(lambda l: l[1] == "G1") + sel(lambda l: l[1] == "G2" and l[2] in (0, 1))
window = sel(lambda l: l[1] == "G2" and l[2] in (1, 2, 3))
def open_contacts(P):
    Pf = np.array([[mid(v) for v in p] for p in P]); Bf = np.array([[mid(v) for v in r] for r in B]); C = []; gap = None
    for i in range(len(P)):
        for j in range(i, len(P)):
            for mm in itertools.product(range(-3, 4), repeat=2):
                if i == j and mm <= (0, 0): continue
                rf = Pf[j] - Pf[i] + np.array(mm) @ Bf
                if rf @ rf > 1.6: continue
                r = [P[j][a] - P[i][a] + mm[0] * B[0][a] + mm[1] * B[1][a] for a in range(3)]
                d2 = r[0] ** 2 + r[1] ** 2 + r[2] ** 2
                if d2.a <= 1 <= d2.b: C.append((i, j, (mm[0], mm[1], 0), r))
                elif d2.a <= 1: raise ValueError("overlap?")
    return C
def certify_rank(P, name):
    C = open_contacts(P); N = len(P); A = jam_matrix(C, N, fix=-1)    # no sphere fixed
    nv = len(A[0]); Af = np.array([[mid(x) for x in row] for row in A]); target = nv - 5
    s = np.linalg.svd(Af, compute_uv=False); print(f"{name}: spheres {N}, contacts {len(C)}, nv {nv}, float rank {(s > 1e-9*s[0]).sum()}")
    _, _, pr = qr(Af, pivoting=True); cols = sorted(pr[:target])          # independent columns
    _, _, rr = qr(Af[:, cols].T, pivoting=True); rows = sorted(rr[:target])
    sub = [[A[r][c_] for c_ in cols] for r in rows]
    rhs = [iv.mpf(1)] * target
    t = time.time(); ok = iv_solve(sub, rhs) is not None
    print(f"   {target}x{target} submatrix regular (interval Krawczyk): {ok}  ({time.time()-t:.0f}s)")
    return ok
ok1 = certify_rank(piece, "interface piece 2+3+2"); ok2 = certify_rank(window, "FCC 3-layer window")
print("R3 CERTIFIED:", ok1 and ok2)
