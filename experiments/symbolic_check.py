import pickle, sympy as sp, mpmath as mp, numpy as np
from glue import canon
mp.mp.dps = 30
D = pickle.load(open("symbolic_DK.pkl", "rb"))
X, Y = sp.symbols("X Y"); la, lb = sp.symbols("l_a l_b", positive=True)
m = {x: sp.symbols(f"m0{x} m1{x} m2{x} m3{x}") for x in "ab"}
P = sp.Poly(D, X, Y)
print("D_K = sum of", [f"X^{a}Y^{b}" for a, b in P.monoms()])
def blk(n):
    Xs, L = canon(n); z = np.sort(Xs[:, 2] - Xs[:, 2].min()); return z, float(L[2, 2])
za, ha = blk(5); zb, hb = blk(6)
sub = {la: ha, lb: hb}
for j in range(4): sub[m["a"][j]] = float(np.sum(za ** j)); sub[m["b"][j]] = float(np.sum(zb ** j))
src = open("window_general.py").read().split('if __name__ != "__main__"')[0]; ns = {}; exec(src, ns)
blocks = {"a": ([mp.mpf(float(v)) for v in za], mp.mpf(ha)), "b": ([mp.mpf(float(v)) for v in zb], mp.mpf(hb))}
s5 = sp.sqrt(5); l1, l2 = 3 + s5, 3 - s5
for K in range(4):
    sym = float(D.subs(sub).subs({X: l1**K, Y: l2**K}))
    num = float(ns["DK"](K, blocks))
    print(f"K={K}: symbolic {sym:.10e}  direct {num:.10e}  rel diff {abs(sym-num)/abs(num):.1e}")
C = float(P.coeff_monomial(X**3 * Y).subs(sub)); print("leading coefficient C for Σ7 blocks:", C)
for mono in P.monoms():
    print(f"  coeff X^{mono[0]}Y^{mono[1]} (Σ7 blocks) =", float(P.coeff_monomial(X**mono[0] * Y**mono[1]).subs(sub)))
