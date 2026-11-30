"""Glue jammed single-block states S_n (grain1 = 3 layers, grain2 = n layers) into arbitrary block sequences."""
import numpy as np, sys
import sigma7_twist3d as T, twist_refine as t
from jam3d import jam_test, max_hole, contacts

REF = np.array([[T.b1[0], T.b1[1], 0], [T.b2[0], T.b2[1], 0]])

def canon(n):
    A = np.load(f"slp2_3_{n}_0.npy"); X, L = A[:-3], A[-3:]
    P = np.vstack([L[:2], np.cross(L[0], L[1])]); Rf = np.vstack([REF, np.cross(REF[0], REF[1])])
    Q = np.linalg.solve(P, Rf)                  # P Q = Rf, Q orthogonal
    assert np.allclose(Q @ Q.T, np.eye(3), atol=1e-8)
    X = X @ Q; L = L @ Q
    c = X[:21].mean(0); X = X - c              # align on grain-1 centroid
    return X, L

def compare_g1(ns):
    X0, L0 = canon(ns[0])
    for n in ns[1:]:
        X, L = canon(n); inv = np.linalg.inv(L0); worst = 0
        for p in X[:21]:
            d = X0[:21] - p; f = d @ inv; f -= np.round(f); worst = max(worst, np.min(np.linalg.norm(f @ L0, axis=1)))
        print("grain1 of n=%d vs n=%d: max mismatch %.2e" % (n, ns[0], worst))

def glue(seq):
    Xs = []; off = np.zeros(3)
    for n in seq:
        X, L = canon(n); Xs.append(X + off); off = off + L[2]
    L = np.vstack([REF, off]); return np.vstack(Xs), L

if __name__ == "__main__":
    compare_g1([3, 4, 5, 6, 7])
    for s in sys.argv[1:]:
        seq = [int(a) for a in s.split(",")]
        X, L = glue(seq)
        try:
            keep = t.local_rattlers(X, L, 1e-7)
            w, nc, deg = jam_test(X[keep], L, tol=1e-7)
            V = abs(np.linalg.det(L))
            print(f"seq={seq} N={len(X)} backbone {len(keep)}/{len(X)} contacts {nc} max motion {w:.3g} "
                  f"excess/interface {(V-len(X)/np.sqrt(2))/(2*len(seq)):.6f} hole {max_hole(X, L, reps=2):.4f}", flush=True)
        except ValueError as e: print(seq, "overlap", e)
