"""R1/R4 for sequences with n_k in {3,4,...}: the cyclic sequence below contains every ordered adjacent pair from {3,4,5};
blocks with n >= 6 are locally identical to n = 5 (slab interior is exact FCC)."""
from certify_all import *
from scipy.spatial import cKDTree
seq = [3, 3, 4, 4, 5, 5, 3, 5, 4, 3]
t = time.time(); P, L, lab = block_seq(seq); C, gap = contacts_and_gap(P, L)
print(f"R1 blocks {seq}: spheres {len(P)}, exact contacts {len(C)}, min d^2-1 over non-contacts >= {mp.nstr(mp.mpf(gap), 4)} ({time.time()-t:.0f}s)")
import fastjam
X = np.array([[mid(v) for v in p] for p in P]); Lf = fastjam.lll3(np.array([[mid(v) for v in r] for r in L]))
X = ((X @ np.linalg.inv(Lf)) % 1) @ Lf
print('reduced cell row norms', np.round(np.linalg.norm(Lf, axis=1), 3))
k = [int(np.ceil(np.linalg.norm(Lf[i]) / 0.04)) for i in range(3)]
tree = cKDTree(np.vstack([X + np.array(n) @ Lf for n in itertools.product([-1, 0, 1], repeat=3)]))
g = [np.arange(k[i]) / k[i] for i in range(3)]; worst = 0
for a in g[0]:
    F = np.array(np.meshgrid([a], g[1], g[2], indexing="ij")).reshape(3, -1).T
    d, _ = tree.query(F @ Lf); worst = max(worst, d.max())
diam = sum(np.linalg.norm(Lf[i]) / k[i] for i in range(3))
print(f"R4: hole radius <= {worst + diam/2 + 1e-9:.4f}  SATURATED: {worst + diam/2 + 1e-9 < 1}")
