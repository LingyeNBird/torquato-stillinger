"""Local lemma: the open piece P = (top 2 layers of a G2 slab) + G1 + (bottom 2 layers of next G2 slab), in-plane
periodic (exact CSL cell), open in z. Flexes (dx, eps sym, tr eps = 0) preserving all internal contacts should be
exactly translations (3) + affine simple shears dx = w z (2): kernel dim 5."""
import numpy as np, itertools
from stress_compat2 import insert
EPS = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
def piece(n=5, below=2, above=2):
    X, L, t = insert(n)                 # block: G1 = 0..20 ; G2 layers k at 21+7k ...
    G1 = X[:21]
    top = [X[21 + 7 * k: 28 + 7 * k] - L[2] for k in range(n - below, n)]    # G2 top layers of previous period
    bot = [X[21 + 7 * k: 28 + 7 * k] for k in range(above)]
    return np.vstack(top + [G1] + bot), L[:2]
def kernel_dim(P, B, tol=1e-8):
    N = len(P); nv = 3 * N + 6; rows = []; Binv = None
    for i in range(N):
        for j in range(i, N):
            for m in itertools.product(range(-3, 4), repeat=2):
                if i == j and m <= (0, 0): continue
                r = P[j] - P[i] + np.array(m) @ B; d = np.linalg.norm(r)
                if d < 1 - 1e-7: raise ValueError("overlap")
                if abs(d - 1) < tol:
                    row = np.zeros(nv); row[3 * j:3 * j + 3] += r; row[3 * i:3 * i + 3] -= r
                    for k, (a, b) in enumerate(EPS): row[3 * N + k] = r[a] * r[b] * (1 if a == b else 2)
                    rows.append(row)
    tr = np.zeros(nv); tr[3 * N:3 * N + 3] = 1; rows.append(tr)
    A = np.array(rows); s = np.linalg.svd(A, compute_uv=False)
    return A, nv - (s > 1e-9 * s[0]).sum(), s
for below, above in [(1, 1), (2, 2), (3, 3)]:
    P, B = piece(7, below, above); A, kd, s = kernel_dim(P, B)
    print(f"piece with {below}+3+{above} layers: spheres {len(P)}, contacts {len(A)-1}, kernel dim {kd}, "
          f"smallest nonzero sv {s[len(s)-kd-1] if kd < len(s) else s[-1]:.3e}")
