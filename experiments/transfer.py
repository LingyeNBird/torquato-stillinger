"""Zero-mode analysis via the period jump. For a (3,n) block: unknowns dx (sphere 0 fixed), eps (6, tr=0), jump g (3);
contacts crossing the top of the period (n2 != 0) see dx + n2*g. Kernel = flexes of the open-in-z block.
Claim: kernel is parametrized by eps; g = G_n eps with G_n = J + n D; glued sequence is injective iff
 K*J + N*D (restricted to the kernel's eps-space) is injective."""
import numpy as np
from stress_compat2 import insert, contacts_exact
EPS = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
def system(n):
    X, L, t = insert(n); C = contacts_exact(X, L); N = len(X)
    nv = 3 * (N - 1) + 6 + 3; rows = []
    for (i, j, nn) in C:
        r = X[j] - X[i] + np.array(nn) @ L; row = np.zeros(nv)
        if j: row[3 * (j - 1):3 * j] += r
        if i: row[3 * (i - 1):3 * i] -= r
        for k, (a, b) in enumerate(EPS): row[3 * (N - 1) + k] = r[a] * r[b] * (1 if a == b else 2)
        row[3 * (N - 1) + 6:] = nn[2] * r
        rows.append(row)
    tr = np.zeros(nv); tr[3 * (N - 1):3 * (N - 1) + 3] = 1; rows.append(tr)
    return np.array(rows), N
res = {}
for n in [3, 5, 6, 7, 9]:
    A, N = system(n); U, s, Vt = np.linalg.svd(A); tol = 1e-9 * s[0]
    ker = Vt[(s > tol).sum():] if len(s) == A.shape[1] else None
    rank = (s > tol).sum(); kdim = A.shape[1] - rank
    K = Vt[rank:]                                  # kernel basis rows
    E = K[:, 3 * (N - 1):3 * (N - 1) + 6]; G = K[:, 3 * (N - 1) + 6:]
    # express g as linear function of (eps_xz, eps_yz)
    Exy = E[:, [4, 5]]; M = np.linalg.lstsq(Exy, G, rcond=None)[0].T     # g = M @ (eps_xz, eps_yz)
    consistency = np.abs(Exy @ M.T - G).max()
    print(f"n={n}: kernel dim {kdim}, eps components in kernel (max |.|) {np.round(np.abs(E).max(0), 6)}, "
          f"g affine-in-eps residual {consistency:.1e}")
    print("   G_n =", np.round(M, 8).tolist(), " smallest sv", np.linalg.svd(M, compute_uv=False)[-1])
    res[n] = M
J = None
D = (res[7] - res[5]) / 2; J = res[5] - 5 * D
print("D =", np.round(D, 8).tolist()); print("J =", np.round(J, 8).tolist())
for n in [3, 6, 9]: print(f"check G_{n} - (J+nD):", np.abs(res[n] - (J + n * D)).max())
np.save("transfer_JD.npy", np.array([J, D]))
