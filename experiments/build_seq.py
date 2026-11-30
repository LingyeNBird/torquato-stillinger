"""Multi-block bicrystal laminate: grains alternate (unrotated 3 layers, rotated n_k layers); SLP-jam; test."""
import numpy as np, itertools, sys
import sigma7_twist3d as T, twist_refine as t
from slp3d import slp, mindist
from jam3d import jam_test, max_hole

def build_seq(ns, grid=24):
    grains = []
    for k, n in enumerate(ns):
        grains.append([T.layer(T.offs[j % 3]) for j in range(3)])
        grains.append([T.layer(T.offs[j % 3], rot=True) for j in range(n)])
    placed = [grains[0]]; zs = [0.0]; X = []
    gaps = []
    for G in grains[1:]:
        lo = placed[-1]
        cand = sorted(((t.gap_fn(lo, G, (u / grid) * T.b1 + (v / grid) * T.b2), (u / grid) * T.b1 + (v / grid) * T.b2)
                       for u, v in itertools.product(range(grid), repeat=2)), key=lambda q: q[0])
        s, g = min((t.refine(lo, G, c) for _, c in cand[:6]), key=lambda q: q[1])
        placed.append([P + s for P in G]); gaps.append(g)
    # closing interface: top grain -> first grain (shift c via lattice vector)
    cand = sorted(((t.gap_fn(placed[-1], placed[0], (u / grid) * T.b1 + (v / grid) * T.b2), (u / grid) * T.b1 + (v / grid) * T.b2)
                   for u, v in itertools.product(range(grid), repeat=2)), key=lambda q: q[0])
    c, gc = min((t.refine(placed[-1], placed[0], q) for _, q in cand[:6]), key=lambda q: q[1])
    z = 0
    for gi, G in enumerate(placed):
        if gi > 0: z += gaps[gi - 1] - T.h
        for P in G:
            X += [[p[0], p[1], z] for p in P]; z += T.h
    H = z - T.h + gc
    L = np.array([[T.b1[0], T.b1[1], 0], [T.b2[0], T.b2[1], 0], [c[0], c[1], H]])
    return np.array(X), L

if __name__ == "__main__":
    ns = [int(a) for a in sys.argv[1].split(",")]; seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    X, L = build_seq(ns)
    rng = np.random.default_rng(seed)
    X = X * 1.04 + rng.normal(scale=0.02, size=X.shape); L = L * 1.04
    md = mindist(X, L); X /= md; L /= md
    X, L = slp(X, L, steps=600, D=0.05, E=0.01, tol=1e-10)
    V = abs(np.linalg.det(L)); dens = len(X) * np.pi / 6 / V
    keep = t.local_rattlers(X, L, 1e-9)
    w, nc, deg = jam_test(X[keep], L, tol=1e-9)
    print(f"ns={ns} seed={seed} N={len(X)} density {dens:.5f} excess/interface {(V-len(X)/np.sqrt(2))/(2*len(ns)):.4f} "
          f"backbone {len(keep)}/{len(X)} contacts {nc} max motion {w} hole {max_hole(X, L, reps=2):.4f}", flush=True)
    np.save(f"seq_{'_'.join(map(str, ns))}_{seed}.npy", np.vstack([X, L]))
