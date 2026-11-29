"""Exact-rational crude-interval margin for the certificates, as Lean will check them.

Per tile T of word w (right endpoint after letters 0..T):
  v_T = (n_a p_a + n_b p_b - y0 - delta + eps (n_a q_a + n_b q_b)) / r,
  delta in [-eta, eta], eps in [-eps0, eps0].
Lower bound of sum_T psi_{x_T} sqrt(max(1 - v_T^2, 0)) using per-term intervals.
"""
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
import math, sys, json
getcontext().prec = 60
D = Decimal
s2, s7, s17, s3 = D(2).sqrt(), D(7).sqrt(), D(17).sqrt(), D(3).sqrt()
t = s3 / s7
hA, hB = t * (4 + 2 * s2), t * (7 + 2 * s2)
l1, l2 = (1 + s17) / 2, (1 - s17) / 2
lam = (12 - 18 * l2) / (hA - l2 * hB)
psa, psb = 12 - lam * hA, 18 - lam * hB
A = (hA - l2 * hB) / (l1 - l2); B = (l1 * hB - hA) / (l1 - l2)
pa, pb, qa, qb = A * l1, A, B * l2, B
vals = dict(s2=s2, t=t, s17=s17, lam=lam, psa=psa, psb=psb, pa=pa, pb=pb, qa=qa, qb=qb, l2=l2)
W = Fr(1, 10**12)
def enc(x):
    """rational enclosure [lo, hi] of width ~1e-12"""
    f = Fr(str(x)).limit_denominator(10**15)
    return (f - W, f + W)
E = {k: enc(v) for k, v in vals.items()}
for k, v in vals.items(): print(f"{k:5s} = {v:.15f}")

def sqrt_lo(x):  # rational s >= 0 with s^2 <= x
    if x <= 0: return Fr(0)
    s = Fr(math.isqrt(int(x * 10**24)), 10**12)
    assert s * s <= x; return s
def sqrt_hi(x):
    s = Fr(math.isqrt(int(x * 10**24)) + 1, 10**12)
    assert s * s >= x; return s

def margin(word, y0, r, eta, eps0, sign):
    na = nb = 0; total = Fr(0); terms = []
    P = -E["psa"][0]           # |psi_a| upper bound (psi_a < 0)
    l2abs_lo = -E["l2"][1]
    Kt = P / (l2abs_lo - 1)
    for ch in word:
        if ch == "a": na += 1
        else: nb += 1
        c1lo = na * E["pa"][0] + nb * E["pb"][0]; c1hi = na * E["pa"][1] + nb * E["pb"][1]
        c2 = abs(na * E["qa"][0]) + abs(nb * E["qb"][1]) + Fr(1, 10**9)   # |n_a q_a + n_b q_b| bound (generous)
        vlo = (c1lo - y0 - eta - eps0 * c2) / r
        vhi = (c1hi - y0 + eta + eps0 * c2) / r
        vmax2 = max(vlo * vlo, vhi * vhi)
        vmin2 = Fr(0) if vlo <= 0 <= vhi else min(vlo * vlo, vhi * vhi)
        psi = E["psa"] if ch == "a" else E["psb"]
        # sign * psi * sqrt(...)
        sp = (sign * psi[0], sign * psi[1]) if sign > 0 else (sign * psi[1], sign * psi[0])
        if sp[0] >= 0:   # positive coefficient: need lower bound on sqrt
            s = sqrt_lo(1 - vmax2) if vmax2 < 1 else Fr(0)
            contrib = sp[0] * s; kind = "lo"
        else:            # negative coefficient: need upper bound on sqrt
            S = sqrt_hi(1 - vmin2) if vmin2 < 1 else Fr(0)
            contrib = sp[0] * S; kind = "hi"; s = S
        terms.append(dict(ch=ch, na=na, nb=nb, vlo=vlo, vhi=vhi, kind=kind, s=s))
        total += contrib
    return total, 2 * Kt, terms

if __name__ == "__main__":
    eta, eps0 = Fr(1, 20), Fr(1, 10**4)
    for word, y0, sign in [("aabbbbabbbbabbbbabbbbabbbbaa", Fr(7355, 100), 1), ("bbbaaaaabbbbaaaaabbbb", Fr(654, 10), -1)]:
        tot, twoK, _ = margin(word, y0, 60, eta, eps0, sign)
        print(f"sign={sign:+d}: lower bound {float(tot):.5f}  2K <= {float(twoK):.5f}  margin {float(tot - twoK):.5f}")
    # ratio bound for eps0
    rho = (-E["l2"][0]) / ((1 + Fr(str(s17)).limit_denominator(10**12) ) / 2 - W)
    print("|l2|/l1 <=", float(rho), " rho^20 =", float(rho ** 20))
