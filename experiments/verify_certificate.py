"""Rigorous (interval-arithmetic) verification of the two certificates for a->abbbb, b->a.

Checks, with mpmath interval arithmetic (all constants enclosed rigorously):
  |S~(y)| >= 2*Ktilde + margin   for all y in [y0 - eta, y0 + eta]
where S~(y) = sum_T sqrt(1 - ((y - b_T)/r)^2)_+ * psi_{x_T} over tiles of the legal word w
(b_T = right endpoints, PF lengths p_x), Ktilde = P / (|lam2| - 1).
The neighbourhood is handled by a grid of spacing g plus the 1/2-Hölder bound
|sqrt(1-v^2)_+ - sqrt(1-w^2)_+| <= sqrt(2|v-w|).
"""
from mpmath import iv, mpf
iv.dps = 40
s2, s3, s7, s17 = iv.sqrt(2), iv.sqrt(3), iv.sqrt(7), iv.sqrt(17)
l1, l2 = (1 + s17) / 2, (1 - s17) / 2
# block heights / rows (unit-diameter disks): h(H) = sqrt3/sqrt7 * ((H-2) + 2 sqrt2)
h = {"a": s3 / s7 * (4 + 2 * s2), "b": s3 / s7 * (7 + 2 * s2)}
m = {"a": iv.mpf(12), "b": iv.mpf(18)}
# M = [[1,1],[4,0]] (M[x][y] = #x in sigma(y)); right PF eigenvector v1 = (l1, 4)
v1 = {"a": l1, "b": iv.mpf(4)}
lam = (m["a"] * v1["a"] + m["b"] * v1["b"]) / (h["a"] * v1["a"] + h["b"] * v1["b"])
psi = {x: m[x] - lam * h[x] for x in "ab"}
# check psi is a left lam2-eigenvector: psi.M = lam2 psi
chk_a = psi["a"] * 1 + psi["b"] * 4 - l2 * psi["a"]
chk_b = psi["a"] * 1 + psi["b"] * 0 - l2 * psi["b"]
# PF lengths: left PF eigenvector component of h: h = p + q with p.M = l1 p, q.M = l2 q
# left eigenvectors: w1 = (l1, 1)?  w.M = l w  ->  (w_a + 4 w_b, w_a) = l (w_a, w_b) -> w_a = l w_b
w1 = {"a": l1, "b": iv.mpf(1)}; w2 = {"a": l2, "b": iv.mpf(1)}
# solve h = A w1 + B w2
B = (h["a"] - l1 * h["b"]) / (l2 - l1); A = h["b"] - B
p = {x: A * w1[x] for x in "ab"}
P = max(abs(psi["a"]).b, abs(psi["a"] + psi["b"]).b, abs(psi["a"] + 2 * psi["b"]).b, abs(psi["a"] + 3 * psi["b"]).b)
Kt = iv.mpf(P) / (abs(l2) - 1)
print("lam_bar in", lam, "\npsi_a in", psi["a"], "\npsi_b in", psi["b"])
print("eigen-check (should contain 0):", chk_a, chk_b)
print("p_a in", p["a"], " p_b in", p["b"], "\nP <=", mpf(P), " 2*Ktilde <=", (2 * Kt).b)

def S_interval(word, y, r):
    """Enclosure of S~(y) for word (tiles laid from 0), y an interval."""
    tot = iv.mpf(0); pos = iv.mpf(0)
    for ch in word:
        pos = pos + p[ch]                   # right endpoint b_T
        v = (y - pos) / r
        q = 1 - v * v
        if q.b <= 0: continue
        root = iv.sqrt(iv.mpf([max(q.a, 0), q.b]))
        tot = tot + root * psi[ch]
    return tot

def certify(word, y0, r, eta, grid, sign):
    r = iv.mpf(r); n = len(word)
    holder = n * max(abs(psi["a"]).b, abs(psi["b"]).b) * iv.sqrt(2 * iv.mpf(grid / 2) / r).b  # between grid pts
    worst = None
    k = int(round(2 * eta / grid))
    for i in range(k + 1):
        y = iv.mpf(y0 - eta + i * grid)
        val = sign * S_interval(word, y, r)
        lo = (val.a - holder).a            # rigorous lower endpoint
        worst = lo if worst is None or lo < worst else worst
    margin = (worst - (2 * Kt).b).a        # rigorous lower bound on the margin
    print(f"sign={sign:+d} word={word} y0={y0} r={r.a} eta={eta}: "
          f"min sign*S >= {float(mpf(worst)):.5f}, 2K <= {float(mpf((2*Kt).b)):.5f}, margin >= {float(mpf(margin)):.5f}  -> {'OK' if margin > 0 else 'FAIL'}")
    return margin > 0

if __name__ == "__main__":
    import sys, json
    certs = json.loads(sys.argv[1])
    ok = all(certify(c["word"], c["y0"], c["r"], c["eta"], c["grid"], c["sign"]) for c in certs)
    print("ALL CERTIFICATES VERIFIED" if ok else "SOME CERTIFICATE FAILED")
