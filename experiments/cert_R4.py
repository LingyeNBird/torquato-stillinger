"""R4: saturation. For the (3,5) block (all local environments of any sequence with n_k >= 5 occur in it):
 sup_x dist(x, centres) <= max over a fractional grid + half the grid-cell diameter (+ float margin) < 1."""
from certify_all import *
from scipy.spatial import cKDTree
for ns in [[5], [5, 6]]:
    P, L, lab = block_seq(ns)
    X = np.array([[mid(v) for v in p] for p in P]); Lf = np.array([[mid(v) for v in r] for r in L])
    k = [int(np.ceil(np.linalg.norm(Lf[i]) / 0.04)) for i in range(3)]
    imgs = np.vstack([X + np.array(n) @ Lf for n in itertools.product([-1, 0, 1, 2], repeat=3)])
    tree = cKDTree(imgs)
    g = [np.arange(k[i]) / k[i] for i in range(3)]
    worst = 0
    for a in g[0]:
        F = np.array(np.meshgrid([a], g[1], g[2], indexing="ij")).reshape(3, -1).T
        d, _ = tree.query(F @ Lf); worst = max(worst, d.max())
    diam = sum(np.linalg.norm(Lf[i]) / k[i] for i in range(3))
    bound = worst + diam / 2 + 1e-9
    print(f"blocks {ns}: grid {k}, max grid distance {worst:.4f}, half-diameter {diam/2:.4f} -> hole radius <= {bound:.4f}  SATURATED: {bound < 1}")
