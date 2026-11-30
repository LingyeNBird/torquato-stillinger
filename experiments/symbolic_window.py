"""Exact symbolic derivation of the aligned-window difference D_K for a^5b/ab with GENERIC block data.
Block x: height l_x and level-0 plane moments m_j(x) = sum_planes (offset)^j, j = 0..3 (arbitrary planes/masses).
Level-K supertile quantities are exact polynomials in X = lam1^K, Y = lam2^K (lam = 3 ± √5): we solve the moment
recursions by coefficient matching (no resonances), verify them as identities, then expand D_K."""
import sympy as sp, itertools
s5 = sp.sqrt(5); l1, l2 = 3 + s5, 3 - s5
X, Y = sp.symbols("X Y")
la, lb = sp.symbols("l_a l_b", positive=True)
m = {x: sp.symbols(f"m0{x} m1{x} m2{x} m3{x}") for x in "ab"}
sig = {"a": "aaaaab", "b": "ab"}
def nf(e): return sp.expand(sp.radsimp(sp.expand(e)))
def shift(e): return nf(e.subs({X: l1 * X, Y: l2 * Y}, simultaneous=True))
monos = lambda d: [X**a * Y**b for a in range(d + 1) for b in range(d + 1 - a) if a + b >= 1]
def solve_family(deg, rhs_fn, init):
    """unknown polynomials Q[x] (degree<=deg in X,Y, no constant) with Q_{K+1}[x] = rhs_fn(Q_K)[x] and Q_0[x] = init[x]."""
    C = {x: [sp.Symbol(f"c_{x}_{i}") for i in range(len(monos(deg)))] for x in "ab"}
    Q = {x: sum(c * mo for c, mo in zip(C[x], monos(deg))) for x in "ab"}
    eqs = []
    rhs = rhs_fn(Q)
    for x in "ab":
        diff = sp.Poly(nf(shift(Q[x]) - rhs[x]), X, Y)
        eqs += diff.coeffs()
        eqs.append(nf(Q[x].subs({X: 1, Y: 1}) - init[x]))
    sol = sp.solve(eqs, [c for x in "ab" for c in C[x]], dict=True)
    assert len(sol) == 1, "not uniquely solvable"
    Qs = {x: nf(Q[x].subs(sol[0])) for x in "ab"}
    for x in "ab":                                   # verify recursion identity exactly
        assert nf(shift(Qs[x]) - rhs_fn(Qs)[x]) == 0 and nf(Qs[x].subs({X: 1, Y: 1}) - init[x]) == 0
    return Qs
# lengths
Lsol = solve_family(1, lambda Q: {x: sum(Q[c] for c in sig[x]) for x in "ab"}, {"a": la, "b": lb})
print("L_K(a) =", sp.simplify(Lsol["a"])); print("L_K(b) =", sp.simplify(Lsol["b"]))
# moments mu_j, j = 0..3 ; mu_j(sigma x) = sum_i sum_q C(j,q) O_i^{j-q} mu_q(x_i)
mus = []
for j in range(4):
    def rhs(Q, j=j):
        out = {}
        for x in "ab":
            tot = 0; O = 0
            for c in sig[x]:
                tot += Q[c] + sum(sp.binomial(j, q) * O**(j - q) * mus[q][c] for q in range(j))
                O += Lsol[c]
            out[x] = nf(tot)
        return out
    mus.append(solve_family(j + 1, rhs, {x: m[x][j] for x in "ab"}))
    print(f"mu_{j} solved", flush=True)
import pickle; pickle.dump((Lsol, mus), open("symbolic_moments.pkl", "wb"))
# window difference
La, Lb = Lsol["a"], Lsol["b"]; R = (4 * La + Lb) / 2
lo1, hi1 = La + R, 2 * La + R; lo2, hi2 = 2 * La + R, 3 * La + R
t = sp.Symbol("t")
def Fz(z): return R**2 * z - z**3 / 3
def pieces(lo, hi):     # list of (region test on t-position, polynomial in t)
    return [(lo - R, hi - R, Fz(R) - Fz(lo - t)), (hi - R, lo + R, Fz(hi - t) - Fz(lo - t)), (lo + R, hi + R, Fz(hi - t) - Fz(-R))]
w = "".join(sig[c] for c in sig["a"])                  # sigma^2(a), 32 letters
num = {la: sp.Rational(13, 10), lb: 1, X: 7, Y: sp.Rational(1, 3)}   # generic numeric point to decide regions
D = 0; start = 0
for c in w:
    L = Lsol[c]; mid_ = (start + L / 2).subs(num)
    for sgn, (lo, hi) in [(1, (lo2, hi2)), (-1, (lo1, hi1))]:
        for a_, b_, poly in pieces(lo, hi):
            if a_.subs(num) < mid_ < b_.subs(num):
                # sum over planes of poly(t) with t = start + u : expand in u, use moments
                u = sp.Symbol("u"); pu = sp.Poly(sp.expand(poly.subs(t, start + u)), u)
                for (k,), coef in pu.terms(): D += sgn * coef * mus[k][c]
    start += L
D = nf(D)
P = sp.Poly(D, X, Y)
print("monomials present:", sorted(P.monoms(), reverse=True))
for mono in [(4, 0), (3, 0), (3, 1)]:
    cf = sp.factor(sp.nsimplify(sp.simplify(P.coeff_monomial(X**mono[0] * Y**mono[1]))))
    print(f"coefficient of X^{mono[0]} Y^{mono[1]}:", cf)
pickle.dump(D, open("symbolic_DK.pkl", "wb"))
