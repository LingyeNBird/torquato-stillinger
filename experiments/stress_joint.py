"""Item 3: joint positive stresses on blocks (3,3), (3,4), (3,5) such that every contact touching G1 carries the same
force in all block types (=> any sequence over {3,4,5,...} glues), with the (3,5) stress layer-compatible + isotropic."""
from certify_all import *
def block_data(n):
    P, L, lab = block_seq([n]); N = len(P); C, gap = contacts_and_gap(P, L)
    A = jam_matrix(C, N); Af = np.array([[mid(x) for x in row] for row in A])
    def key(s):                      # normalised sphere label: G1 index, or G2 layer counted from bottom/top
        b, part, x = lab[s]
        if part == "G1": return ("G1", x)
        l = x; idx = (s - 21) % 7
        return ("G2b", l, idx) if l < 2 else (("G2t", n - 1 - l, idx) if l > n - 3 else ("G2m", l, idx))
    keys = []; g1 = []
    for t, (i, j, nn, r) in enumerate(C):
        rf = tuple(np.round([mid(v) for v in r], 6))
        ki, kj = key(i), key(j)
        # periodic image across the top: G2 top -> next G1 ; record orientation-independent key
        k_ = (ki, kj, rf) if (ki, kj) <= (kj, ki) else (kj, ki, tuple(-np.array(rf)))
        keys.append(k_)
        if ki[0] == "G1" or kj[0] == "G1": g1.append(t)
    return dict(P=P, L=L, lab=lab, C=C, A=A, Af=Af, keys=keys, g1=g1, N=N)
if __name__ == "__main__":
    D = {n: block_data(n) for n in [3, 4, 5]}
    for n in D: print(n, "contacts", len(D[n]["C"]), "G1-touching", len(D[n]["g1"]))
    # common G1-touching keys
    ref = {D[5]["keys"][t]: t for t in D[5]["g1"]}
    for n in [3, 4]:
        ks = {D[n]["keys"][t] for t in D[n]["g1"]}
        print(n, "G1-touching keys matching (3,5):", len(ks & set(ref)), "of", len(ks))
    # (3,5) compatibility rows (as in cert_R2)
    d5 = D[5]; C5, P5, L5, lab5 = d5["C"], d5["P"], d5["L"], d5["lab"]
    lay = lambda k: lab5[k][2] if lab5[k][1] == "G2" else None
    def cls(a, b): return [k for k, (i, j, nn, r) in enumerate(C5) if lay(i) is not None and lay(j) is not None and {lay(i), lay(j)} == {a, b}]
    lo, hi, in2 = cls(1, 2), cls(2, 3), cls(2, 2)
    Pf = np.array([[mid(v) for v in p] for p in P5]); Lf = np.array([[mid(v) for v in r] for r in L5])
    tauf = np.array([mid(v) for v in tau]); Lp = np.vstack([Lf[:2], [0, 0, 1]]); Lpi = np.linalg.inv(Lp)
    def low(k):
        i, j, nn, r = C5[k]; rf = np.array([mid(v) for v in r])
        return (Pf[i], rf) if rf[2] > 0 else (Pf[j] + np.array(nn) @ Lf, -rf)
    pairs_ = []
    for a in lo:
        pa, ra = low(a)
        for b in hi:
            pb, rb = low(b); f = (pb - pa - tauf) @ Lpi; f[:2] -= np.round(f[:2])
            if np.allclose(ra, rb, atol=1e-9) and np.linalg.norm(f @ Lp) < 1e-8: pairs_.append((a, b)); break
    sizes = {n: len(D[n]["C"]) + 1 for n in D}; off = {3: 0, 4: sizes[3], 5: sizes[3] + sizes[4]}; M = sum(sizes.values())
    rows = []
    for n in D:
        Af = D[n]["Af"]
        for col in range(Af.shape[1]):
            row = np.zeros(M); row[off[n]:off[n] + sizes[n]] = Af[:, col]; rows.append(row)
    for a, b in pairs_:
        row = np.zeros(M); row[off[5] + a] = 1; row[off[5] + b] = -1; rows.append(row)
    idx = set(in2 + hi); R5 = [np.array([mid(v) for v in C5[k][3]]) for k in range(len(C5))]
    def S(a, b): return np.array([R5[k][a] * R5[k][b] if k in idx else 0 for k in range(len(C5))] + [0])
    trS = (S(0, 0) + S(1, 1) + S(2, 2)) / 3
    for (a, b) in [(0, 0), (1, 1), (0, 1)]:
        row = np.zeros(M); row[off[5]:off[5] + sizes[5]] = S(a, b) - (trS if a == b else 0); rows.append(row)
    ref = {D[5]["keys"][t]: t for t in D[5]["g1"]}
    for n in [3, 4]:
        for t in D[n]["g1"]:
            row = np.zeros(M); row[off[n] + t] = 1; row[off[5] + ref[D[n]["keys"][t]]] = -1; rows.append(row)
    E = np.array(rows)
    res = linprog(np.zeros(M), A_eq=E, b_eq=np.zeros(len(E)), bounds=[(1, None)] * M, method="highs")
    print("joint LP:", res.status, res.message)
    if res.status == 0:
        np.save("stress_joint_y0.npy", res.x)
        s = np.linalg.svd(E, compute_uv=False); print("E", E.shape, "rank", (s > 1e-9 * s[0]).sum())
