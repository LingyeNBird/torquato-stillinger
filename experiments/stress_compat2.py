"""(3,n) states built exactly from the certified (3,3) state by inserting FCC layers into G2; test whether a positive
self-stress exists that is layer-compatible on a middle G2 layer (with / without isotropy of the one-layer tensor)."""
import pickle, itertools, numpy as np, mpmath as mp, sys
from scipy.optimize import linprog
from stress_compat import build_A
mp.mp.dps = 50
Xs, L3s, C3 = pickle.load(open("hp_3.pkl", "rb"))
X3 = np.array([[float(mp.mpf(v)) for v in x] for x in Xs]); L33 = np.array([float(mp.mpf(v)) for v in L3s])
s3 = np.sqrt(3); B = np.array([[2, s3, 0], [-0.5, 1.5 * s3, 0]])
tau = np.array([0.357142857142857, 0.453632, 0.816497])     # refined below
def insert(n):
    """layers of G2: k=0..2 in X3[21+7k : 28+7k]; layer k+1 = layer k + tau (mod in-plane lattice)."""
    G1 = X3[:21]; L0 = X3[21:28]
    tau_ = np.mean(X3[28:35], 0) - np.mean(X3[21:28], 0)      # crude; fix by exact centroid relation mod lattice
    # robust tau: match layer 1 to layer 0 shifted
    Linv = np.linalg.inv(np.vstack([B, [0, 0, 1]]))
    t = X3[28] - X3[21]
    for cand in X3[28:35]:
        d = cand - X3[21]; ok = True
        for p in X3[21:28]:
            q = p + d; f = (X3[28:35] - q) @ Linv; f[:, :2] -= np.round(f[:, :2])
            if np.min(np.linalg.norm(f @ np.vstack([B, [0, 0, 1]]), axis=1)) > 1e-8: ok = False; break
        if ok: t = d; break
    G2 = [L0 + k * t for k in range(n)]
    L3 = L33 + (n - 3) * t
    return np.vstack([G1] + G2), np.vstack([B, L3]), t
def contacts_exact(X, L, tol=1e-8):
    inv = np.linalg.inv(L); out = []
    for i in range(len(X)):
        for j in range(i, len(X)):
            d = X[j] - X[i]; f = d @ inv; m0 = -np.round(f)
            for nn in itertools.product([-1, 0, 1], repeat=3):
                nn = m0 + np.array(nn)
                if i == j and tuple(nn) <= (0, 0, 0): continue
                r = d + nn @ L; dist = np.linalg.norm(r)
                if dist < 1 - 1e-7: raise ValueError("overlap")
                if abs(dist - 1) < tol: out.append((i, j, tuple(int(a) for a in nn)))
    return out
def test(n, mid, iso):
    X, L, t = insert(n); C = contacts_exact(X, L); A, R = build_A(X, L, C); m = len(A)
    lay = lambda k: None if k < 21 else (k - 21) // 7
    def cls(a, b):
        out = []
        for idx, (i, j, nn) in enumerate(C):
            if lay(i) is not None and lay(j) is not None and {lay(i), lay(j)} == {a, b}: out.append(idx)
        return out
    def low(idx):
        i, j, nn = C[idx]; r = R[idx]
        return (X[i], r) if r[2] > 0 else (X[j] + np.array(nn) @ L, -r)
    lo, hi = cls(mid - 1, mid), cls(mid, mid + 1); in1 = [k for k in cls(mid, mid)]
    Lp = np.vstack([B, [0, 0, 1]]); Lpi = np.linalg.inv(Lp); pairs = []
    for a in lo:
        pa, ra = low(a)
        for b in hi:
            pb, rb = low(b)
            f = (pb - pa - t) @ Lpi; f[:2] -= np.round(f[:2])
            if np.allclose(ra, rb, atol=1e-9) and np.linalg.norm(f @ Lp) < 1e-8: pairs.append((a, b)); break
    Aeq = [A.T]; beq = [np.zeros(A.shape[1])]
    for a, b in pairs:
        row = np.zeros(m); row[a] = 1; row[b] = -1; Aeq.append(row[None]); beq.append([0])
    if iso:
        idxs = in1 + hi
        S = lambda a, b: np.array([R[k][a] * R[k][b] if k in idxs else 0 for k in range(m - 1)] + [0])
        tr = (S(0, 0) + S(1, 1) + S(2, 2)) / 3
        for (a, b) in [(0, 0), (1, 1), (0, 1), (0, 2), (1, 2)]:
            Aeq.append((S(a, b) - (tr if a == b else 0))[None]); beq.append([0])
    Aeq = np.vstack(Aeq); beq = np.concatenate([np.ravel(b) for b in beq])
    res = linprog(np.zeros(m), A_eq=Aeq, b_eq=beq, bounds=[(1, None)] * m, method="highs")
    return len(X), len(C), len(pairs), res.status, (res.x if res.status == 0 else None)
if __name__ == "__main__":
    for n, mid in [(3, 1), (5, 2), (7, 3), (9, 4)]:
        for iso in [False, True]:
            N, nc, npairs, st, y = test(n, mid, iso)
            print(f"n={n} mid={mid} iso={iso}: N={N} contacts={nc} matched={npairs} LP status={st}", flush=True)
