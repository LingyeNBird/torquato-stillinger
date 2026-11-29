"""Pick explicit +/- certificates (legal word, normalised centre) for a→abbbb, b→a."""
import math
import numpy as np
rules = {"a": "abbbb", "b": "a"}
s17 = math.sqrt(17); l1, l2 = (1 + s17) / 2, (1 - s17) / 2
s3, s6, s7 = math.sqrt(3), math.sqrt(6), math.sqrt(7)
dy1 = s3 / (2 * s7); sy = s6 / s7 - dy1
h = {"a": 2 * (5 * dy1 + sy), "b": 2 * (8 * dy1 + sy)}; m = {"a": 12, "b": 18}
M = np.array([[1, 1], [4, 0]], float)
w, V = np.linalg.eig(M); v1 = np.abs(V[:, np.argmax(w)])
lam = (m["a"] * v1[0] + m["b"] * v1[1]) / (h["a"] * v1[0] + h["b"] * v1[1])
psi = {x: m[x] - lam * h[x] for x in "ab"}
def lin(f, x, k):
    n = np.linalg.matrix_power(M, k)[:, "ab".index(x)]; return n[0] * f["a"] + n[1] * f["b"]
c = {x: lin(psi, x, 40) / l2 ** 40 for x in "ab"}
p = {x: lin(h, x, 40) / l1 ** 40 for x in "ab"}
P = 0.0
for x in "ab":
    s = 0.0
    for ch in rules[x]:
        P = max(P, abs(s)); s += c[ch]
Kt = P / (abs(l2) - 1)
print(f"lam_bar={lam:.6f} psi={psi} c={c} p={p} P={P:.5f} Ktilde={Kt:.5f} 2K={2*Kt:.5f}")
word = "a"
while len(word) < 200000: word = "".join(rules[ch] for ch in word)
lens = np.array([p[ch] for ch in word]); cs = np.array([c[ch] for ch in word])
b = np.cumsum(lens)  # right endpoints
for r in [40, 60, 80]:
    ys = np.arange(r + 10, b[-1] - r - 10, 0.25)[:120000]
    S = np.array([np.sum(np.sqrt(np.clip(1 - ((y - b[np.searchsorted(b, y - r):np.searchsorted(b, y + r) + 1]) / r) ** 2, 0, None))
                          * cs[np.searchsorted(b, y - r):np.searchsorted(b, y + r) + 1]) for y in ys])
    for sign in (+1, -1):
        i = int(np.argmax(sign * S)); y0 = ys[i]
        lo, hi = np.searchsorted(b, y0 - r - 1e-9) - 1, np.searchsorted(b, y0 + r) + 1
        lo = max(lo, 0); wd = word[lo:hi + 1]
        # robustness: smallest |S| over a neighbourhood of half-width eta
        for eta in (0.05, 0.1, 0.2):
            nb = [abs(S[j]) for j in range(len(ys)) if abs(ys[j] - y0) <= eta]
            pass
        nbmin = min(sign * S[j] for j in range(max(0, i - 2), min(len(ys), i + 3)))  # ±0.5
        print(f"r={r} sign={sign:+d}: S={S[i]:+.4f} margin over 2K={sign*S[i]-2*Kt:+.4f}  "
              f"min over ±0.5: {nbmin:+.4f}  word_len={len(wd)}  word={wd}")
