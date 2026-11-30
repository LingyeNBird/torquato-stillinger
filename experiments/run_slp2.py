import numpy as np, sys
import twist_refine as t
from slp3d import slp, mindist
from jam3d import jam_test
N1, N2, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
X, L, _, _ = t.build_refined(N1, N2)
rng = np.random.default_rng(seed)
X = X * 1.04 + rng.normal(scale=0.02, size=X.shape); L = L * 1.04
md = mindist(X, L); X /= md; L /= md
X, L = slp(X, L, steps=400, D=0.05, E=0.01, tol=1e-10)
dens = len(X) * np.pi / 6 / abs(np.linalg.det(L))
keep = t.local_rattlers(X, L, 1e-9)
w, nc, deg = jam_test(X[keep], L, tol=1e-9)
z = X[:, 2] @ np.ones(1) if False else None
print(f"N1={N1} N2={N2} seed={seed} density {dens:.5f} excess {(abs(np.linalg.det(L))-len(X)/np.sqrt(2))/2:.4f} backbone {len(keep)}/{len(X)} contacts {nc} max motion {w}", flush=True)
np.save(f"slp2_{N1}_{N2}_{seed}.npy", np.vstack([X, L]))
