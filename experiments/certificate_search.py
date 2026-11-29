"""Search for a finite certificate for the non-Pisot lower bound.

Renormalised tiling: letters x ∈ {a,b} with PF lengths p_x and excess masses c_x
(phi(sigma^k(x)) = c_x * lam2^k exactly). For a window of normalised radius r (in PF units),
S(y) = sum_T sqrt(1 - ((y - a_T)/r)^2)_+ * c_T   (a_T = left endpoint of tile T).
Rigorous error per level: |E| <= 2K (normalised), K = sup partial excess in a supertile / |lam2|^j.
Certificate: some y with |S(y)| > 2K (+ margin).
"""
import math, sys
import numpy as np

SUBS = {"abbbb_a": {"a": "abbbb", "b": "a"}, "abbb_a": {"a": "abbb", "b": "a"}}
s3, s6, s7 = math.sqrt(3), math.sqrt(6), math.sqrt(7)
dy1 = s3 / (2 * s7); sy = s6 / s7 - dy1
hgt = {"a": 2 * (5 * dy1 + sy), "b": 2 * (8 * dy1 + sy)}
mass = {"a": 12, "b": 18}

def analyse(name):
    rules = SUBS[name]
    M = np.array([[rules[y].count(x) for y in "ab"] for x in "ab"], float)  # M[x,y] = #x in σ(y)
    w, V = np.linalg.eig(M); i1 = int(np.argmax(w)); l1, l2 = w[i1], w[1 - i1]
    freq = np.abs(V[:, i1]); freq /= freq.sum()
    lam_bar = (mass["a"] * freq[0] + mass["b"] * freq[1]) / (hgt["a"] * freq[0] + hgt["b"] * freq[1])
    phi0 = {x: mass[x] - lam_bar * hgt[x] for x in "ab"}
    # c_x: phi(σ^k x) = c_x l2^k ; exact via eigen-decomposition of the functional
    def phik(x, k):
        n = np.linalg.matrix_power(M, k)[:, "ab".index(x)]
        return n[0] * phi0["a"] + n[1] * phi0["b"]
    c = {x: phik(x, 30) / l2 ** 30 for x in "ab"}
    # PF lengths: ell_k(x) ~ l1^k p_x
    def ellk(x, k):
        n = np.linalg.matrix_power(M, k)[:, "ab".index(x)]
        return n[0] * hgt["a"] + n[1] * hgt["b"]
    p = {x: ellk(x, 30) / l1 ** 30 for x in "ab"}
    # P = max over letters and proper prefixes of σ(x) of |sum c over prefix|  (prefix of children, level j-1 -> factor l2^{-1})
    P = 0.0
    for x in "ab":
        s = 0.0
        for ch in rules[x]:
            P = max(P, abs(s)); s += c[ch]
    # K bound: K_j <= P |l2|^{j-1} + K_{j-1}  ->  K <= P/(|l2|-1) + K0 (K0/|l2|^j -> 0)
    Kbound = P / (abs(l2) - 1)
    # exact sup partial excess (normalised) at a high level, for comparison
    def sup_partial(x, k):
        word = x
        for _ in range(k): word = "".join(rules[ch] for ch in word)
        cum = np.cumsum([phi0[ch] for ch in word])
        return max(abs(cum.min()), abs(cum.max()), abs(phi0["b"]), abs(phi0["a"])) / abs(l2) ** k
    Kexact = max(sup_partial(x, 10 if name == "abbbb_a" else 12) for x in "ab")
    print(f"{name}: l1={l1:.4f} l2={l2:.4f} beta={math.log(abs(l2))/math.log(l1):.4f}")
    print(f"  c={c}  p={p}  lam_bar={lam_bar:.5f}  P={P:.4f}  Kbound={Kbound:.4f}  Kexact~{Kexact:.4f}")
    # renormalised level-0 tiling = fixed point with lengths p, masses c
    word = "a"
    while len(word) < 400000: word = "".join(rules[ch] for ch in word)
    lens = np.array([p[ch] for ch in word]); cs = np.array([c[ch] for ch in word])
    a = np.concatenate([[0.0], np.cumsum(lens)[:-1]])
    best = []
    for r in [5, 10, 20, 40, 80, 160, 320]:
        ys = np.linspace(r + 1, a[-1] - r - 1, 4000)
        S = np.empty_like(ys)
        for i, y in enumerate(ys):
            lo, hi = np.searchsorted(a, y - r), np.searchsorted(a, y + r)
            u = (y - a[max(lo-1,0):hi]) / r
            S[i] = np.sum(np.sqrt(np.clip(1 - u * u, 0, None)) * cs[max(lo-1,0):hi])
        frac = np.mean(np.abs(S) > 2 * Kexact)
        best.append((r, np.abs(S).max(), frac))
        print(f"  r={r:4d}: max|S|={np.abs(S).max():8.3f}  std(S)={S.std():7.3f}  "
              f"frac(|S|>2Kexact)={frac:.3f}  frac(|S|>2Kbound)={np.mean(np.abs(S) > 2*Kbound):.3f}")

for n in sys.argv[1:] or SUBS:
    analyse(n)
