"""Find a positive self-stress of the (3,3) state that is layer-compatible inside G2:
 forces on layer0->layer1 contacts equal those on the translated layer1->layer2 contacts, and the
 one-layer tensor (in-plane contacts of layer 1 + layer1->layer2 contacts) is isotropic.
Such a stress extends to every (3,n) block and to every glued block sequence."""
import pickle, itertools, numpy as np, mpmath as mp
from scipy.optimize import linprog
mp.mp.dps = 50
Xs, L3s, C = pickle.load(open("hp_3.pkl", "rb"))
X = np.array([[float(mp.mpf(v)) for v in x] for x in Xs]); L3 = np.array([float(mp.mpf(v)) for v in L3s])
s3 = np.sqrt(3); L = np.array([[2, s3, 0], [-0.5, 1.5 * s3, 0], L3])
EPS = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
def build_A(X, L, C, fix=0):
    N = len(X); nv = 3 * N + 6; A = []; R = []
    for (i, j, n) in C:
        r = X[j] - X[i] + np.array(n) @ L; R.append(r); row = np.zeros(nv)
        row[3 * j:3 * j + 3] += r; row[3 * i:3 * i + 3] -= r
        for k, (a, b) in enumerate(EPS): row[3 * N + k] = r[a] * r[b] * (1 if a == b else 2)
        A.append(row)
    tr = np.zeros(nv); tr[3 * N:3 * N + 3] = -1; A.append(tr)
    A = np.array(A); keep = [c for c in range(nv) if c // 3 != fix or c >= 3 * N]
    return A[:, keep], np.array(R)
layer = lambda k: None if k < 21 else (k - 21) // 7
def classify(C):
    in1, l01, l12 = [], [], []
    for idx, (i, j, n) in enumerate(C):
        li, lj = layer(i), layer(j)
        if li is None or lj is None: continue
        if li == lj == 1: in1.append(idx)
        elif {li, lj} == {0, 1}: l01.append(idx)
        elif {li, lj} == {1, 2}: l12.append(idx)
    return in1, l01, l12
if __name__ == "__main__":
    A, R = build_A(X, L, C); m = len(A)
    in1, l01, l12 = classify(C)
    print("contacts: layer1 in-plane", len(in1), " 0-1", len(l01), " 1-2", len(l12))
    # match 0-1 contacts to 1-2 contacts: same r vector (up to sign) and lower sphere translated by tau
    def lower_upper(idx):
        i, j, n = C[idx]; r = R[idx]
        return (X[i], r) if r[2] > 0 else (X[j] + np.array(n) @ L, -r)
    tau = None; Linv = np.linalg.inv(L); pairs = []
    for a in l01:
        pa, ra = lower_upper(a)
        for b in l12:
            pb, rb = lower_upper(b)
            if np.allclose(ra, rb, atol=1e-9):
                d = pb - pa; f = d @ Linv; f[:2] -= np.round(f[:2])   # mod in-plane lattice
                if tau is None or np.allclose(f @ L, tau, atol=1e-9):
                    if tau is None: tau = f @ L
                    pairs.append((a, b)); break
    print("matched pairs", len(pairs), "tau", np.round(tau, 6))
    Aeq = [A.T]; beq = [np.zeros(A.shape[1])]
    for a, b in pairs:
        row = np.zeros(m); row[a] = 1; row[b] = -1; Aeq.append(row[None]); beq.append([0])
    # layer tensor isotropic: S_ab - S_cc/3 delta = 0 (5 independent)
    S = lambda idxs, a, b: np.array([R[k][a] * R[k][b] if k in set(idxs) else 0 for k in range(m - 1)] + [0])
    for (a, b) in [(0, 0), (1, 1), (0, 1), (0, 2), (1, 2)]:
        row = S(in1 + l12, a, b)
        if a == b: row = row - (S(in1 + l12, 0, 0) + S(in1 + l12, 1, 1) + S(in1 + l12, 2, 2)) / 3
        Aeq.append(row[None]); beq.append([0])
    Aeq = np.vstack(Aeq); beq = np.concatenate([np.ravel(b) for b in beq])
    res = linprog(-np.r_[np.zeros(m - 1), 0], A_eq=Aeq, b_eq=beq, bounds=[(1, None)] * m, method="highs")
    print("compatible positive stress LP:", res.status, res.message)
    if res.status == 0:
        np.save("stress_compat.npy", res.x); print("min y", res.x.min(), "max y", res.x.max())
