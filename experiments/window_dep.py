import mpmath as mp
from window_general import DK, l1, l2
mp.mp.dps = 30
def C(blocks, K=5): return DK(K, blocks) / (l2 ** K * l1 ** (3 * K))
base = {"a": ([mp.mpf(0), mp.mpf(0.5)], mp.mpf(2.6)), "b": ([mp.mpf(0)], mp.mpf(1.0))}
print("base", mp.nstr(C(base), 10))
moved = {"a": ([mp.mpf(0.3), mp.mpf(2.0)], mp.mpf(2.6)), "b": ([mp.mpf(0.7)], mp.mpf(1.0))}
print("internal planes moved (same m, l)", mp.nstr(C(moved), 10))
for s in [2, 3]:
    sc = {k: ([z * s for z in v[0]], v[1] * s) for k, v in base.items()}
    print(f"lengths x{s}", mp.nstr(C(sc) / C(base), 8), "(l^3 would give", s ** 3, ")")
for ma, mb in [(2, 1), (3, 1), (2, 2), (4, 1)]:
    bl = {"a": ([mp.mpf(0)] * ma, mp.mpf(2.6)), "b": ([mp.mpf(0)] * mb, mp.mpf(1.0))}
    print(f"m=({ma},{mb})  m_a l_b - m_b l_a = {ma*1.0 - mb*2.6:+.2f}  C = {mp.nstr(C(bl), 10)}  ratio {mp.nstr(C(bl)/(ma*1.0-mb*2.6), 8)}")
