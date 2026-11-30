"""Generalised aligned-window difference for a^5b/ab with arbitrary block heights and internal plane lists.
Windows at level K: R = (4La+Lb)/2, W1 = [La+R, 2La+R], W2 = W1 + La, planes of sigma^{K+2}(a).
D_K = sum_planes [H_{W2} - H_{W1}](t); compare with lam2^K lam1^{3K} and with (m_a l_b - m_b l_a)."""
import numpy as np, mpmath as mp
mp.mp.dps = 40
sig = {"a": "aaaaab", "b": "ab"}
def word(k, start="a"):
    w = start
    for _ in range(k): w = "".join(sig[c] for c in w)
    return w
def Fz(R, z): return R * R * z - z ** 3 / 3
def H(R, lo, hi, t):           # integral over y in [lo,hi] of (R^2-(y-t)^2)_+
    a = max(lo, t - R); b = min(hi, t + R)
    return 0 if b <= a else Fz(R, b - t) - Fz(R, a - t)
def DK(K, blocks):
    La = sum(blocks[c][1] for c in word(K, "a")); Lb = sum(blocks[c][1] for c in word(K, "b"))
    R = (4 * La + Lb) / 2; lo1 = La + R; lo2 = 2 * La + R
    tot = mp.mpf(0); pos = mp.mpf(0)
    for c in word(K + 2):
        zs, h = blocks[c]
        for z in zs:
            t = pos + z; tot += H(R, lo2, lo2 + La, t) - H(R, lo1, lo1 + La, t)
        pos += h
    return tot
l1, l2 = 3 + mp.sqrt(5), 3 - mp.sqrt(5)
def test(blocks, name, Ks=range(0, 6)):
    ma, la = len(blocks["a"][0]), blocks["a"][1]; mb, lb = len(blocks["b"][0]), blocks["b"][1]
    print(f"{name}: m_a l_b - m_b l_a = {mp.nstr(ma*lb - mb*la, 6)}")
    for K in Ks:
        d = DK(K, blocks); print(f"   K={K}  D_K={mp.nstr(d, 10)}   D_K/(l2^K l1^3K)={mp.nstr(d/(l2**K*l1**(3*K)), 10)}")
if __name__ != "__main__": raise SystemExit
s5 = mp.sqrt(5)
test({"a": ([mp.mpf(0)], 2 + s5), "b": ([mp.mpf(0)], mp.mpf(1))}, "Lean eigen case (check: 57+25√5 ≈ %s)" % mp.nstr(57 + 25 * s5, 8), range(0, 4))
test({"a": ([mp.mpf(0)], mp.mpf(1.3)), "b": ([mp.mpf(0)], mp.mpf(1))}, "generic lengths, unit masses")
from glue import canon
def blk(n):
    X, L = canon(n); z = np.sort(X[:, 2] - X[:, 2].min()); return ([mp.mpf(float(v)) for v in z], mp.mpf(float(L[2, 2])))
test({"a": blk(5), "b": blk(6)}, "Σ7 blocks a=(3,5), b=(3,6)", range(0, 5))
