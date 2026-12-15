#!/usr/bin/env python3
"""Pure-stdlib generator for TorquatoStillinger/Laminate3DGeneric/Closed.lean and Window.lean.

Computes exact closed forms over Q(sqrt(5))[la, lb, m0a, m0b, m1a, m1b][X, Y] for L_K(x),
mu_{0,K}(x), mu_{1,K}(x) (x in {a, b}) and the exact aligned-window difference D_K for the
substitution a |-> a^5 b, b |-> ab with arbitrary positive heights la, lb > 0 and arbitrary
finite lists of internal horizontal planes per block.

Remarkable algebraic cancellation: in the 7-tile aligned window sum for D_K, BOTH the cubic
moment mu_{3,K} AND the quadratic moment mu_{2,K} cancel identically to zero, leaving
  D_K = -La^2 Lb mu_0(a) + (2 La^3 - La^2 Lb) mu_0(b) - 2 La Lb mu_1(a) + 2 La^2 mu_1(b).
Every Lean proof obligation is verified by `linear_combination (Q) * s5_sq` with exact quotient Q
computed modulo s5^2 - 5 using only Python's standard library (`fractions.Fraction`).
"""
from fractions import Fraction

# ---------------------------------------------------------------------------
# Exact arithmetic in Q(sqrt(5)) = {a + b * s5 : a, b in Q}
# ---------------------------------------------------------------------------
ZERO5 = (Fraction(0), Fraction(0))
ONE5 = (Fraction(1), Fraction(0))

def add5(u, v): return (u[0] + v[0], u[1] + v[1])
def sub5(u, v): return (u[0] - v[0], u[1] - v[1])
def mul5(u, v): return (u[0]*v[0] + 5*u[1]*v[1], u[0]*v[1] + u[1]*v[0])
def inv5(u):
    d = u[0]*u[0] - 5*u[1]*u[1]
    assert d != 0
    return (u[0]/d, -u[1]/d)
def pow5(u, n):
    r = ONE5
    for _ in range(n): r = mul5(r, u)
    return r

LAM1_5 = (Fraction(3), Fraction(1))
LAM2_5 = (Fraction(3), Fraction(-1))

# ---------------------------------------------------------------------------
# Exact multivariate polynomials in Q[s5, la, lb, m0a, m0b, m1a, m1b, X, Y]
# (s5 treated as an indeterminate, reduced explicitly modulo s5^2 - 5 when needed)
# ---------------------------------------------------------------------------
VARS = ["s5", "la", "lb", "m0a", "m0b", "m1a", "m1b", "X", "Y"]
NV = len(VARS)
VIDX = {v: i for i, v in enumerate(VARS)}

def r_zero(): return {}
def r_const(q):
    q = Fraction(q)
    return {(0,)*NV: q} if q != 0 else {}
def r_var(name):
    e = [0]*NV; e[VIDX[name]] = 1
    return {tuple(e): Fraction(1)}
def r_add(P, Q):
    R = dict(P)
    for k, v in Q.items():
        nv = R.get(k, Fraction(0)) + v
        if nv == 0: R.pop(k, None)
        else: R[k] = nv
    return R
def r_sub(P, Q):
    R = dict(P)
    for k, v in Q.items():
        nv = R.get(k, Fraction(0)) - v
        if nv == 0: R.pop(k, None)
        else: R[k] = nv
    return R
def r_neg(P): return {k: -v for k, v in P.items()}
def r_scale(c, P):
    c = Fraction(c)
    if c == 0: return {}
    return {k: c*v for k, v in P.items()}
def r_mul(P, Q):
    R = {}
    for k1, v1 in P.items():
        for k2, v2 in Q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            nv = R.get(k, Fraction(0)) + v1*v2
            if nv == 0: R.pop(k, None)
            else: R[k] = nv
    return R
def r_pow(P, n):
    res = r_const(1)
    for _ in range(n): res = r_mul(res, P)
    return res

def r_divmod_s5(P):
    """Exact polynomial division of P by (s5^2 - 5): returns (Q, R) with P = Q*(s5^2 - 5) + R
    and deg_{s5}(R) <= 1."""
    Q = {}
    cur = dict(P)
    while True:
        hi = [(k, v) for k, v in cur.items() if k[0] >= 2]
        if not hi:
            break
        k, v = max(hi, key=lambda kv: kv[0][0])
        del cur[k]
        # k[0] >= 2: v * s^d = v * s^{d-2} * (s^2 - 5) + 5 * v * s^{d-2}
        k_low = (k[0] - 2,) + k[1:]
        Q[k_low] = Q.get(k_low, Fraction(0)) + v
        if Q[k_low] == 0: del Q[k_low]
        cur[k_low] = cur.get(k_low, Fraction(0)) + 5 * v
        if cur[k_low] == 0: del cur[k_low]
    return Q, cur

def r_subs(P, mapping):
    """Substitute variable names -> polynomials in Q[s5, ...]."""
    res = r_zero()
    for k, v in P.items():
        term = r_const(v)
        for idx, exp in enumerate(k):
            if exp:
                base = mapping[VARS[idx]] if VARS[idx] in mapping else r_var(VARS[idx])
                term = r_mul(term, r_pow(base, exp))
        res = r_add(res, term)
    return res

# ---------------------------------------------------------------------------
# Solve L_K, mu_{0,K}, mu_{1,K} in Q(sqrt(5))[la, lb, m0a, m0b, m1a, m1b][X, Y]
# ---------------------------------------------------------------------------
PVARS = VARS[1:]  # without s5
NP = len(PVARS)
PIDX = {v: i for i, v in enumerate(PVARS)}

def p_zero(): return {}
def p_var(name):
    e = [0]*NP; e[PIDX[name]] = 1
    return {tuple(e): ONE5}
def p_add(P, Q):
    R = dict(P)
    for k, v in Q.items():
        nv = add5(R.get(k, ZERO5), v)
        if nv == ZERO5: R.pop(k, None)
        else: R[k] = nv
    return R
def p_sub(P, Q):
    R = dict(P)
    for k, v in Q.items():
        nv = sub5(R.get(k, ZERO5), v)
        if nv == ZERO5: R.pop(k, None)
        else: R[k] = nv
    return R
def p_scale5(c5, P):
    if c5 == ZERO5: return {}
    return {k: mul5(c5, v) for k, v in P.items()}
def p_mul(P, Q):
    R = {}
    for k1, v1 in P.items():
        for k2, v2 in Q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            nv = add5(R.get(k, ZERO5), mul5(v1, v2))
            if nv == ZERO5: R.pop(k, None)
            else: R[k] = nv
    return R
def p_eval_XY1(P):
    ix, iy = PIDX["X"], PIDX["Y"]
    R = {}
    for k, v in P.items():
        nk = list(k); nk[ix] = 0; nk[iy] = 0; nk = tuple(nk)
        nv = add5(R.get(nk, ZERO5), v)
        if nv == ZERO5: R.pop(nk, None)
        else: R[nk] = nv
    return R
def p_split_XY(P):
    ix, iy = PIDX["X"], PIDX["Y"]
    out = {}
    for k, v in P.items():
        pq = (k[ix], k[iy])
        nk = list(k); nk[ix] = 0; nk[iy] = 0; nk = tuple(nk)
        out.setdefault(pq, {})[nk] = v
    return out
def p_mul_XY(P, p, q):
    ix, iy = PIDX["X"], PIDX["Y"]
    R = {}
    for k, v in P.items():
        nk = list(k); nk[ix] += p; nk[iy] += q
        R[tuple(nk)] = v
    return R
def p_to_r(P):
    """Convert Q(sqrt(5))-coeff polynomial to Q[s5, ...] polynomial."""
    R = {}
    for k, (a, b) in P.items():
        if a != 0: R[(0,) + k] = a
        if b != 0: R[(1,) + k] = b
    return R

def solve_2x2(inhom_a, inhom_b, init_a, init_b):
    ia = p_split_XY(inhom_a); ib = p_split_XY(inhom_b)
    Qa = p_zero(); Qb = p_zero()
    for (p, q) in sorted(set(ia.keys()) | set(ib.keys())):
        assert p + q >= 2
        lam = mul5(pow5(LAM1_5, p), pow5(LAM2_5, q))
        det = sub5(mul5(sub5(lam, (Fraction(5), Fraction(0))), sub5(lam, ONE5)), ONE5)
        invd = inv5(det)
        ra = ia.get((p, q), p_zero()); rb = ib.get((p, q), p_zero())
        ca = p_scale5(invd, p_add(p_scale5(sub5(lam, ONE5), ra), rb))
        cb = p_scale5(invd, p_add(ra, p_scale5(sub5(lam, (Fraction(5), Fraction(0))), rb)))
        Qa = p_add(Qa, p_mul_XY(ca, p, q))
        Qb = p_add(Qb, p_mul_XY(cb, p, q))
    da = p_sub(init_a, p_eval_XY1(Qa))
    db = p_sub(init_b, p_eval_XY1(Qb))
    two_s5 = (Fraction(0), Fraction(2))
    v1a = (Fraction(2), Fraction(1)); v2a = (Fraction(2), Fraction(-1))
    c1b = p_scale5(inv5(two_s5), p_sub(da, p_scale5(v2a, db)))
    c2b = p_scale5(inv5(two_s5), p_sub(p_scale5(v1a, db), da))
    Qa = p_add(Qa, p_add(p_mul_XY(p_scale5(v1a, c1b), 1, 0), p_mul_XY(p_scale5(v2a, c2b), 0, 1)))
    Qb = p_add(Qb, p_add(p_mul_XY(c1b, 1, 0), p_mul_XY(c2b, 0, 1)))
    return Qa, Qb

# Solve lengths and moments 0, 1
La_5, Lb_5 = solve_2x2(p_zero(), p_zero(), p_var("la"), p_var("lb"))
M0a_5, M0b_5 = solve_2x2(p_zero(), p_zero(), p_var("m0a"), p_var("m0b"))

# mu_1(a^5 b) = 5*mu_1(a) + mu_1(b) + (0 + 1 + 2 + 3 + 4)*La*mu_0(a) + 5*La*mu_0(b)
#             = 5*mu_1(a) + mu_1(b) + 10*La*mu_0(a) + 5*La*mu_0(b)
# mu_1(a b)   = mu_1(a) + mu_1(b) + La*mu_0(b)
inhom1_a = p_add(p_scale5((Fraction(10), Fraction(0)), p_mul(La_5, M0a_5)),
                 p_scale5((Fraction(5), Fraction(0)), p_mul(La_5, M0b_5)))
inhom1_b = p_mul(La_5, M0b_5)
M1a_5, M1b_5 = solve_2x2(inhom1_a, inhom1_b, p_var("m1a"), p_var("m1b"))

# Convert to Q[s5, la, lb, m0a, m0b, m1a, m1b, X, Y]
cfs = {
    "cfLa": p_to_r(La_5),
    "cfLb": p_to_r(Lb_5),
    "cf0a": p_to_r(M0a_5),
    "cf0b": p_to_r(M0b_5),
    "cf1a": p_to_r(M1a_5),
    "cf1b": p_to_r(M1b_5),
}

# ---------------------------------------------------------------------------
# Lean pretty-printing helpers
# ---------------------------------------------------------------------------
def lean_frac(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℝ)"
    return f"({q.numerator} / {q.denominator} : ℝ)"

def lean_poly(P, var_names=None) -> str:
    if var_names is None:
        var_names = VARS
    if not P:
        return "(0 : ℝ)"
    terms = []
    for k in sorted(P.keys(), reverse=True):
        c = P[k]
        parts = [lean_frac(c)]
        for idx, exp in enumerate(k):
            if exp == 1:
                parts.append(var_names[idx])
            elif exp > 1:
                parts.append(f"{var_names[idx]} ^ {exp}")
        terms.append(" * ".join(parts))
    return " + ".join(terms)

# ---------------------------------------------------------------------------
# Verify and compute quotients for Closed.lean
# ---------------------------------------------------------------------------
s5_r = r_var("s5")
lam1_r = r_add(r_const(3), s5_r)
lam2_r = r_sub(r_const(3), s5_r)

def r_shift(P):
    return r_subs(P, {"X": r_mul(r_var("X"), lam1_r), "Y": r_mul(r_var("Y"), lam2_r)})

def r_at1(P):
    return r_subs(P, {"X": r_const(1), "Y": r_const(1)})

# Base case quotients: cf(1, 1) - init = q * (s5^2 - 5)
inits = {
    "cfLa": r_var("la"), "cfLb": r_var("lb"),
    "cf0a": r_var("m0a"), "cf0b": r_var("m0b"),
    "cf1a": r_var("m1a"), "cf1b": r_var("m1b"),
}
base_q = {}
for nm, P in cfs.items():
    q, rem = r_divmod_s5(r_sub(r_at1(P), inits[nm]))
    assert rem == {}, f"base rem nonzero for {nm}: {rem}"
    base_q[nm] = q

# Step quotients:
# lenG_append on a^5 b and ab; momG_zero_append; momG_one_append
def step_rhs(nm):
    La, Lb = cfs["cfLa"], cfs["cfLb"]
    M0a, M0b = cfs["cf0a"], cfs["cf0b"]
    M1a, M1b = cfs["cf1a"], cfs["cf1b"]
    if nm == "cfLa": return r_add(r_scale(5, La), Lb)
    if nm == "cfLb": return r_add(La, Lb)
    if nm == "cf0a": return r_add(r_scale(5, M0a), M0b)
    if nm == "cf0b": return r_add(M0a, M0b)
    if nm == "cf1a":
        # nested right-associated: A ++ (A ++ (A ++ (A ++ (A ++ B))))
        # mom1(u ++ v) = mom1(u) + (len(u) * mom0(v) + mom1(v))
        def app1(l_u, m0_u, m1_u, m0_v, m1_v):
            return (r_add(m0_u, m0_v), r_add(m1_u, r_add(r_mul(l_u, m0_v), m1_v)))
        m0_r, m1_r = M0b, M1b
        for _ in range(5):
            m0_r, m1_r = app1(La, M0a, M1a, m0_r, m1_r)
        return m1_r
    if nm == "cf1b":
        return r_add(M1a, r_add(r_mul(La, M0b), M1b))
    raise ValueError(nm)

step_q = {}
for nm, P in cfs.items():
    q, rem = r_divmod_s5(r_sub(r_shift(P), step_rhs(nm)))
    assert rem == {}, f"step rem nonzero for {nm}: {rem}"
    step_q[nm] = q

print("All 6 Closed.lean base and step quotients verified (exact zero remainder)!")

# ---------------------------------------------------------------------------
# Compute exact D_K and its quotient modulo s5^2 - 5
# ---------------------------------------------------------------------------
# D_K = -(La^2 * Lb) * M0a + (2 * La^3 - La^2 * Lb) * M0b - (2 * La * Lb) * M1a + (2 * La^2) * M1b
La_r, Lb_r = cfs["cfLa"], cfs["cfLb"]
M0a_r, M0b_r = cfs["cf0a"], cfs["cf0b"]
M1a_r, M1b_r = cfs["cf1a"], cfs["cf1b"]

DK_expr = r_add(
    r_add(
        r_mul(r_neg(r_mul(r_pow(La_r, 2), Lb_r)), M0a_r),
        r_mul(r_sub(r_scale(2, r_pow(La_r, 3)), r_mul(r_pow(La_r, 2), Lb_r)), M0b_r),
    ),
    r_add(
        r_mul(r_neg(r_scale(2, r_mul(La_r, Lb_r))), M1a_r),
        r_mul(r_scale(2, r_pow(La_r, 2)), M1b_r),
    ),
)

_, DK_red = r_divmod_s5(DK_expr)

# Split DK_red by (X, Y) exponents
ix, iy = VIDX["X"], VIDX["Y"]
dk_by_xy = {}
for k, v in DK_red.items():
    pq = (k[ix], k[iy])
    nk = list(k); nk[ix] = 0; nk[iy] = 0
    dk_by_xy.setdefault(pq, {})[tuple(nk)] = v

assert set(dk_by_xy.keys()) == {(3, 1), (2, 2), (2, 1), (1, 3), (1, 2)}, f"unexpected monomials: {dk_by_xy.keys()}"

# Target C_lead = ((17 + 8*s5)/20) * (la + (s5 - 2)*lb)^2 * (la*m0b - lb*m0a)
C_lead_r = r_mul(
    r_mul(
        r_add(r_const(Fraction(17, 20)), r_scale(Fraction(8, 20), s5_r)),
        r_pow(r_add(r_var("la"), r_mul(r_sub(s5_r, r_const(2)), r_var("lb"))), 2),
    ),
    r_sub(r_mul(r_var("la"), r_var("m0b")), r_mul(r_var("lb"), r_var("m0a"))),
)
# Build DK_target using factored C_lead and explicit c22, c21, c13, c12
def with_XY(P, p, q):
    return r_mul(P, r_mul(r_pow(r_var("X"), p), r_pow(r_var("Y"), q)))

DK_target = r_add(
    with_XY(C_lead_r, 3, 1),
    r_add(
        r_add(with_XY(dk_by_xy[(2, 2)], 2, 2), with_XY(dk_by_xy[(2, 1)], 2, 1)),
        r_add(with_XY(dk_by_xy[(1, 3)], 1, 3), with_XY(dk_by_xy[(1, 2)], 1, 2)),
    ),
)

dk_q, dk_rem = r_divmod_s5(r_sub(DK_expr, DK_target))
assert dk_rem == {}, f"DK remainder nonzero: {dk_rem}"
print(f"DK quotient verified (exact zero remainder, {len(dk_q)} terms)!")

# ---------------------------------------------------------------------------
# Emit TorquatoStillinger/Laminate3DGeneric/Closed.lean
# ---------------------------------------------------------------------------
PARAM_SIG = "(la lb m0a m0b m1a m1b X Y : ℝ)"
PARAM_CALL = "D.la D.lb (m0G D false) (m0G D true) (m1G D false) (m1G D true)"

closed_lines = []
closed_lines.append("""module

public import TorquatoStillinger.Laminate3DGeneric.Subst
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Closed forms of generic supertile heights and moments 0, 1

Generated by `scripts/gen/gen_generic3d.py` (pure Python stdlib).

For arbitrary block data `D : BlockData` (`ℓ_a, ℓ_b > 0` and arbitrary finite plane offset lists),
`lenG D (subGN K [x])`, `momG D 0 (subGN K [x])`, and `momG D 1 (subGN K [x])` are exact
polynomials in `X = λ₁^K`, `Y = λ₂^K` over `ℚ(√5)[ℓ_a, ℓ_b, m₀, m₁]`.
Each base case and inductive step is proved by `linear_combination (Q) * s5_sq`.
-/

namespace TorquatoStillinger.Generic3D

noncomputable section

""")

for nm in ["cfLa", "cfLb", "cf0a", "cf0b", "cf1a", "cf1b"]:
    if nm in ("cfLa", "cfLb"):
        sig = "(la lb _m0a _m0b _m1a _m1b X Y : ℝ)"
    elif nm in ("cf0a", "cf0b"):
        sig = "(_la _lb m0a m0b _m1a _m1b X Y : ℝ)"
    else:
        sig = PARAM_SIG
    closed_lines.append(f"def {nm} {sig} : ℝ :=\n  {lean_poly(cfs[nm])}\n\n")

closed_lines.append(f"""set_option maxHeartbeats 2000000 in
/-- **Exact closed forms** for `lenG`, `momG 0`, and `momG 1` on level-`K` supertiles `σ^K(a)`
and `σ^K(b)` for arbitrary block data `D : BlockData`. -/
theorem len_mom_closed (D : BlockData) (K : ℕ) :
    lenG D (subGN K [false]) = cfLa {PARAM_CALL} (lam1 ^ K) (lam2 ^ K) ∧
    lenG D (subGN K [true]) = cfLb {PARAM_CALL} (lam1 ^ K) (lam2 ^ K) ∧
    momG D 0 (subGN K [false]) = cf0a {PARAM_CALL} (lam1 ^ K) (lam2 ^ K) ∧
    momG D 0 (subGN K [true]) = cf0b {PARAM_CALL} (lam1 ^ K) (lam2 ^ K) ∧
    momG D 1 (subGN K [false]) = cf1a {PARAM_CALL} (lam1 ^ K) (lam2 ^ K) ∧
    momG D 1 (subGN K [true]) = cf1b {PARAM_CALL} (lam1 ^ K) (lam2 ^ K) := by
  have h5 := s5_sq
  induction K with
  | zero =>
    simp only [subGN, pow_zero, lenG_singleton, ellG_false, ellG_true,
      momG_single_zero, momG_single_one]
    generalize D.la = la; generalize D.lb = lb
    generalize m0G D false = m0a; generalize m0G D true = m0b
    generalize m1G D false = m1a; generalize m1G D true = m1b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
""")

for nm in ["cfLa", "cfLb", "cf0a", "cf0b", "cf1a", "cf1b"]:
    closed_lines.append(f"    · unfold {nm}; linear_combination ({lean_poly(r_neg(base_q[nm]))}) * h5\n")

closed_lines.append("""  | succ K ih =>
    obtain ⟨hLa, hLb, h0a, h0b, h1a, h1b⟩ := ih
    rw [subGN_succ_false, subGN_succ_true]
    simp only [lenG_append, momG_zero_append, momG_one_append,
      hLa, hLb, h0a, h0b, h1a, h1b, pow_succ]
    generalize D.la = la; generalize D.lb = lb
    generalize m0G D false = m0a; generalize m0G D true = m0b
    generalize m1G D false = m1a; generalize m1G D true = m1b
    generalize lam1 ^ K = X; generalize lam2 ^ K = Y
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
""")

for nm, simp_list in [
    ("cfLa", "cfLa, cfLb, lam1, lam2"),
    ("cfLb", "cfLa, cfLb, lam1, lam2"),
    ("cf0a", "cf0a, cf0b, lam1, lam2"),
    ("cf0b", "cf0a, cf0b, lam1, lam2"),
    ("cf1a", "cfLa, cf0a, cf0b, cf1a, cf1b, lam1, lam2"),
    ("cf1b", "cfLa, cf0b, cf1a, cf1b, lam1, lam2"),
]:
    closed_lines.append(f"    · simp only [{simp_list}]\n      linear_combination ({lean_poly(r_neg(step_q[nm]))}) * h5\n")

closed_lines.append("""
end

end TorquatoStillinger.Generic3D
""")

with open("TorquatoStillinger/Laminate3DGeneric/Closed.lean", "w") as f:
    f.write("".join(closed_lines))
print("Wrote TorquatoStillinger/Laminate3DGeneric/Closed.lean")

# ---------------------------------------------------------------------------
# Emit TorquatoStillinger/Laminate3DGeneric/Window.lean
# ---------------------------------------------------------------------------
VNAMES_D = ["s5", "D.la", "D.lb", "(m0G D false)", "(m0G D true)", "(m1G D false)", "(m1G D true)", "X", "Y"]

window_lines = []
window_lines.append(f"""module

public import TorquatoStillinger.Laminate3DGeneric.Closed

@[expose] public section

/-!
# Generic aligned cubic window difference `D_K` (Appendix B, Step A)

Generated by `scripts/gen/gen_generic3d.py` (pure Python stdlib).

For arbitrary positive block heights `ℓ_a, ℓ_b > 0` and arbitrary finite internal plane lists:
1. Every breakpoint of the piecewise cubic kernel difference `H_{{W_2}} - H_{{W_1}}` (with
   `R_K = (4 L_K(a) + L_K(b)) / 2`, `W_1 = [L_K(a) + R_K, 2 L_K(a) + R_K]`, `W_2 = W_1 + L_K(a)`)
   lands **exactly** on a level-`K` supertile boundary inside `σ^{{K+2}}(a)`.
2. Both `momG D 3` and `momG D 2` cancel identically across the 7 active supertiles (`window_diff_generic_formula`),
   reducing `D_K` to a 4-term linear combination of `momG D 0` and `momG D 1`.
3. Substituting `len_mom_closed` proves the exact symbolic identity (`window_diff_generic`):
     `D_K = C_lead D * X^3 * Y + c22 D * X^2 * Y^2 + c21 D * X^2 * Y + c13 D * X * Y^3 + c12 D * X * Y^2`,
   where `X^4` and `X^3` vanish identically and
     `C_lead D = ((17 + 8 √5) / 20) * (ℓ_a + (√5 - 2) ℓ_b)^2 * (ℓ_a m_b - ℓ_b m_a)`.
4. Whenever `ℓ_a m_b ≠ ℓ_b m_a`, `C_lead D ≠ 0` and `|D_K| ≥ (|C_lead D| / 2) * λ₁^{{3K}} λ₂^K`
   for all sufficiently large `K` (`DK_asymptotic`).
-/

namespace TorquatoStillinger.Generic3D

noncomputable section

/-- Antiderivative of `R² - z²`. -/
def Fz (R z : ℝ) : ℝ := R ^ 2 * z - z ^ 3 / 3

/-- Piecewise cubic window integral `Hpw R lo hi t = ∫_{{lo}}^{{hi}} (R² - (t - y)²)_+ dy`. -/
def Hpw (R lo hi t : ℝ) : ℝ :=
  if t ≤ lo - R then 0
  else if t ≤ hi - R then Fz R R - Fz R (lo - t)
  else if t ≤ lo + R then Fz R (hi - t) - Fz R (lo - t)
  else if t ≤ hi + R then Fz R (hi - t) - Fz R (-R)
  else 0

lemma Hpw_left {{R lo hi t : ℝ}} (_ : 0 ≤ R) (_ : lo ≤ hi) (_ : hi ≤ lo + 2 * R) (ht : t ≤ lo - R) :
    Hpw R lo hi t = 0 := by unfold Hpw; simp only [ht, ↓reduceIte]

lemma Hpw_P1 {{R lo hi t : ℝ}} (_ : 0 ≤ R) (_ : lo ≤ hi) (_ : hi ≤ lo + 2 * R)
    (h1 : lo - R ≤ t) (h2 : t ≤ hi - R) :
    Hpw R lo hi t = Fz R R - Fz R (lo - t) := by
  unfold Hpw
  split_ifs with ha
  · have ht : t = lo - R := le_antisymm ha h1
    subst ht; unfold Fz; ring
  · rfl

lemma Hpw_P2 {{R lo hi t : ℝ}} (_ : 0 ≤ R) (hlh : lo ≤ hi) (h2R : hi ≤ lo + 2 * R)
    (h1 : hi - R ≤ t) (h2 : t ≤ lo + R) :
    Hpw R lo hi t = Fz R (hi - t) - Fz R (lo - t) := by
  unfold Hpw
  split_ifs with ha hb
  · have hlo : lo = hi := by linarith
    have ht : t = hi - R := by linarith
    subst hlo; subst ht; unfold Fz; ring
  · have ht : t = hi - R := le_antisymm hb h1
    subst ht; unfold Fz; ring
  · rfl

lemma Hpw_P3 {{R lo hi t : ℝ}} (_ : 0 ≤ R) (hlh : lo ≤ hi) (h2R : hi ≤ lo + 2 * R)
    (h1 : lo + R ≤ t) (h2 : t ≤ hi + R) :
    Hpw R lo hi t = Fz R (hi - t) - Fz R (-R) := by
  unfold Hpw
  split_ifs with ha hb hc
  · have hR0 : R = 0 := by linarith
    have hlo : lo = hi := by linarith
    have ht : t = lo := by linarith
    subst hR0; subst hlo; subst ht; unfold Fz; ring
  · have hhi : hi = lo + 2 * R := by linarith
    have ht : t = lo + R := by linarith
    subst hhi; subst ht; unfold Fz; ring
  · have ht : t = lo + R := le_antisymm hc h1
    subst ht; unfold Fz; ring
  · rfl

lemma Hpw_right {{R lo hi t : ℝ}} (_ : 0 ≤ R) (hlh : lo ≤ hi) (h2R : hi ≤ lo + 2 * R)
    (ht : hi + R ≤ t) :
    Hpw R lo hi t = 0 := by
  unfold Hpw
  split_ifs with ha hb hc hd
  · rfl
  · have hR0 : R = 0 := by linarith
    have hlo : lo = hi := by linarith
    have ht' : t = lo := by linarith
    subst hR0; subst hlo; subst ht'; unfold Fz; ring
  · have hlo : lo = hi := by linarith
    subst hlo; unfold Fz; ring
  · have ht' : t = hi + R := le_antisymm hd ht
    subst ht'; unfold Fz; ring
  · rfl

/-- Level-`K` supertile lengths, aligned radius `R_K = (4 L_a + L_b) / 2`, and window starts. -/
def LaK (D : BlockData) (K : ℕ) : ℝ := lenG D (subGN K [false])
def LbK (D : BlockData) (K : ℕ) : ℝ := lenG D (subGN K [true])
def RK (D : BlockData) (K : ℕ) : ℝ := (4 * LaK D K + LbK D K) / 2
def lo1K (D : BlockData) (K : ℕ) : ℝ := LaK D K + RK D K
def lo2K (D : BlockData) (K : ℕ) : ℝ := 2 * LaK D K + RK D K

lemma LaK_pos (D : BlockData) (K : ℕ) : 0 < LaK D K := lenG_subGN_pos D K false
lemma LbK_pos (D : BlockData) (K : ℕ) : 0 < LbK D K := lenG_subGN_pos D K true
lemma RK_pos (D : BlockData) (K : ℕ) : 0 < RK D K := by
  unfold RK; linarith [LaK_pos D K, LbK_pos D K]

/-- Difference of the two aligned window kernels shifted by `S`. -/
def gDiffG (D : BlockData) (K : ℕ) (S t : ℝ) : ℝ :=
  Hpw (RK D K) (S + lo2K D K) (S + lo2K D K + LaK D K) t -
  Hpw (RK D K) (S + lo1K D K) (S + lo1K D K + LaK D K) t

lemma VG_split :
    VG = [false] ++ ([false] ++ ([false] ++ ([false] ++ ([false] ++ ([true] ++
         ([false] ++ ([false] ++ List.drop 8 VG))))))) := by
  decide

lemma lenG_VG_subGN (D : BlockData) (K : ℕ) :
    lenG D (subGN K VG) = 26 * LaK D K + 6 * LbK D K := by
  have hVG : VG =
      [false, false, false, false, false, true,
       false, false, false, false, false, true,
       false, false, false, false, false, true,
       false, false, false, false, false, true,
       false, false, false, false, false, true,
       false, true] := by decide
  have haux : ∀ w : List Bool,
      lenG D (subGN K w) = (w.map (fun x => lenG D (subGN K [x]))).sum := by
    intro w
    induction w with
    | nil =>
      have : subGN K [] = [] := by
        induction K with
        | zero => rfl
        | succ k ih => simp [subGN, subG, ih]
      simp [this, lenG]
    | cons x t ih =>
      rw [show x :: t = [x] ++ t from rfl, subGN_append, lenG_append, ih]; simp
  rw [haux, hVG]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold LaK LbK; ring

private lemma planeOffs_sum_append (D : BlockData) (g : ℝ → ℝ) (S : ℝ) (u v : List Bool) :
    ((planeOffs D (u ++ v)).map (fun h => g (S + h))).sum =
      ((planeOffs D u).map (fun h => g (S + h))).sum +
      ((planeOffs D v).map (fun h => g (S + lenG D u + h))).sum := by
  rw [planeOffs_append, List.map_append, List.sum_append, List.map_map]
  congr 1; congr 1
  apply List.map_congr_left
  intro h _; dsimp only [Function.comp_apply]; congr 1; ring

set_option maxHeartbeats 2000000 in
/-- **Exact 4-term moment reduction** for the aligned window difference `D_K`:
both `momG D 3` and `momG D 2` cancel identically across the 7 active supertiles of `σ^K(σ²(a))`,
for every `K ≥ 0`, every shift `S`, and arbitrary block data `D : BlockData`. -/
theorem window_diff_generic_formula (D : BlockData) (K : ℕ) (S : ℝ) :
    ((planeOffs D (subGN K VG)).map (fun h => gDiffG D K S (S + h))).sum =
      -(LaK D K ^ 2 * LbK D K) * momG D 0 (subGN K [false]) +
      (2 * LaK D K ^ 3 - LaK D K ^ 2 * LbK D K) * momG D 0 (subGN K [true]) -
      (2 * LaK D K * LbK D K) * momG D 1 (subGN K [false]) +
      (2 * LaK D K ^ 2) * momG D 1 (subGN K [true]) := by
  set La := LaK D K with hLa_def
  set Lb := LbK D K with hLb_def
  set R := RK D K with hR_def
  set l1 := S + lo1K D K with hl1_def
  set l2 := S + lo2K D K with hl2_def
  have hLa : lenG D (subGN K [false]) = La := rfl
  have hLb : lenG D (subGN K [true]) = Lb := rfl
  have hLa_pos : 0 < La := LaK_pos D K
  have hLb_pos : 0 < Lb := LbK_pos D K
  have hR0 : 0 ≤ R := (RK_pos D K).le
  have hR_eq : R = (4 * La + Lb) / 2 := rfl
  have hl1_eq : l1 = S + La + R := by rw [hl1_def]; unfold lo1K; ring
  have hl2_eq : l2 = S + 2 * La + R := by rw [hl2_def]; unfold lo2K; ring
  have hW1 : l1 ≤ l1 + La := by linarith
  have hW2 : l2 ≤ l2 + La := by linarith
  have hW1' : l1 + La ≤ l1 + 2 * R := by linarith
  have hW2' : l2 + La ≤ l2 + 2 * R := by linarith
  have hg : ∀ t, gDiffG D K S t = Hpw R l2 (l2 + La) t - Hpw R l1 (l1 + La) t := fun _ => rfl
  -- Split `subGN K VG` into its first 8 level-`K` supertiles plus the tail
  conv_lhs => rw [VG_split]
  simp only [subGN_append, planeOffs_sum_append, hLa, hLb]
  have t0 := tileG_zero_sum D (gDiffG D K S) S (subGN K [false]) (fun h _ h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_left hR0 hW2 hW2' (by linarith), Hpw_left hR0 hW1 hW1' (by linarith)]; ring)
  have t1 := tileG_cubic_sum D (gDiffG D K S) (S + La) (subGN K [false])
    (-(Fz R R - Fz R (l1 - (S + La))))
    (-(R ^ 2 - (l1 - (S + La)) ^ 2))
    (-(l1 - (S + La)))
    (-((-1 / 3 : ℝ)))
    (fun h h0 h1 => by
      rw [hLa] at h1
      rw [hg, Hpw_left hR0 hW2 hW2' (by linarith), Hpw_P1 hR0 hW1 hW1' (by linarith) (by linarith)]
      unfold Fz; ring)
  have t2 := tileG_cubic_sum D (gDiffG D K S) (S + La + La) (subGN K [false])
    ((Fz R R - Fz R (l2 - (S + La + La))) - (Fz R (l1 + La - (S + La + La)) - Fz R (l1 - (S + La + La))))
    ((R ^ 2 - (l2 - (S + La + La)) ^ 2) - ((l1 + La - (S + La + La)) ^ 2 - (l1 - (S + La + La)) ^ 2))
    ((l2 - (S + La + La)) - (-((l1 + La - (S + La + La)) - (l1 - (S + La + La)))))
    ((-1 / 3 : ℝ) - 0)
    (fun h h0 h1 => by
      rw [hLa] at h1
      rw [hg, Hpw_P1 hR0 hW2 hW2' (by linarith) (by linarith),
          Hpw_P2 hR0 hW1 hW1' (by linarith) (by linarith)]
      unfold Fz; ring)
  have t3 := tileG_cubic_sum D (gDiffG D K S) (S + La + La + La) (subGN K [false])
    ((Fz R (l2 + La - (S + La + La + La)) - Fz R (l2 - (S + La + La + La))) -
     (Fz R (l1 + La - (S + La + La + La)) - Fz R (l1 - (S + La + La + La))))
    (((l2 + La - (S + La + La + La)) ^ 2 - (l2 - (S + La + La + La)) ^ 2) -
     ((l1 + La - (S + La + La + La)) ^ 2 - (l1 - (S + La + La + La)) ^ 2))
    ((-((l2 + La - (S + La + La + La)) - (l2 - (S + La + La + La)))) -
     (-((l1 + La - (S + La + La + La)) - (l1 - (S + La + La + La)))))
    (0 : ℝ)
    (fun h h0 h1 => by
      rw [hLa] at h1
      rw [hg, Hpw_P2 hR0 hW2 hW2' (by linarith) (by linarith),
          Hpw_P2 hR0 hW1 hW1' (by linarith) (by linarith)]
      unfold Fz; ring)
  have t4 := tileG_cubic_sum D (gDiffG D K S) (S + La + La + La + La) (subGN K [false])
    ((Fz R (l2 + La - (S + La + La + La + La)) - Fz R (l2 - (S + La + La + La + La))) -
     (Fz R (l1 + La - (S + La + La + La + La)) - Fz R (l1 - (S + La + La + La + La))))
    (((l2 + La - (S + La + La + La + La)) ^ 2 - (l2 - (S + La + La + La + La)) ^ 2) -
     ((l1 + La - (S + La + La + La + La)) ^ 2 - (l1 - (S + La + La + La + La)) ^ 2))
    ((-((l2 + La - (S + La + La + La + La)) - (l2 - (S + La + La + La + La)))) -
     (-((l1 + La - (S + La + La + La + La)) - (l1 - (S + La + La + La + La)))))
    (0 : ℝ)
    (fun h h0 h1 => by
      rw [hLa] at h1
      rw [hg, Hpw_P2 hR0 hW2 hW2' (by linarith) (by linarith),
          Hpw_P2 hR0 hW1 hW1' (by linarith) (by linarith)]
      unfold Fz; ring)
  have t5 := tileG_cubic_sum D (gDiffG D K S) (S + La + La + La + La + La) (subGN K [true])
    ((Fz R (l2 + La - (S + La + La + La + La + La)) - Fz R (l2 - (S + La + La + La + La + La))) -
     (Fz R (l1 + La - (S + La + La + La + La + La)) - Fz R (l1 - (S + La + La + La + La + La))))
    (((l2 + La - (S + La + La + La + La + La)) ^ 2 - (l2 - (S + La + La + La + La + La)) ^ 2) -
     ((l1 + La - (S + La + La + La + La + La)) ^ 2 - (l1 - (S + La + La + La + La + La)) ^ 2))
    ((-((l2 + La - (S + La + La + La + La + La)) - (l2 - (S + La + La + La + La + La)))) -
     (-((l1 + La - (S + La + La + La + La + La)) - (l1 - (S + La + La + La + La + La)))))
    (0 : ℝ)
    (fun h h0 h1 => by
      rw [hLb] at h1
      rw [hg, Hpw_P2 hR0 hW2 hW2' (by linarith) (by linarith),
          Hpw_P2 hR0 hW1 hW1' (by linarith) (by linarith)]
      unfold Fz; ring)
  have t6 := tileG_cubic_sum D (gDiffG D K S) (S + La + La + La + La + La + Lb) (subGN K [false])
    ((Fz R (l2 + La - (S + La + La + La + La + La + Lb)) - Fz R (l2 - (S + La + La + La + La + La + Lb))) -
     (Fz R (l1 + La - (S + La + La + La + La + La + Lb)) - Fz R (-R)))
    (((l2 + La - (S + La + La + La + La + La + Lb)) ^ 2 - (l2 - (S + La + La + La + La + La + Lb)) ^ 2) -
     ((l1 + La - (S + La + La + La + La + La + Lb)) ^ 2 - R ^ 2))
    ((-((l2 + La - (S + La + La + La + La + La + Lb)) - (l2 - (S + La + La + La + La + La + Lb)))) -
     (-(l1 + La - (S + La + La + La + La + La + Lb))))
    (0 - (1 / 3 : ℝ))
    (fun h h0 h1 => by
      rw [hLa] at h1
      rw [hg, Hpw_P2 hR0 hW2 hW2' (by linarith) (by linarith),
          Hpw_P3 hR0 hW1 hW1' (by linarith) (by linarith)]
      unfold Fz; ring)
  have t7 := tileG_cubic_sum D (gDiffG D K S) (S + La + La + La + La + La + Lb + La) (subGN K [false])
    ((Fz R (l2 + La - (S + La + La + La + La + La + Lb + La)) - Fz R (-R)))
    (((l2 + La - (S + La + La + La + La + La + Lb + La)) ^ 2 - R ^ 2))
    ((-(l2 + La - (S + La + La + La + La + La + Lb + La))))
    ((1 / 3 : ℝ))
    (fun h h0 h1 => by
      rw [hLa] at h1
      rw [hg, Hpw_P3 hR0 hW2 hW2' (by linarith) (by linarith),
          Hpw_right hR0 hW1 hW1' (by linarith)]
      unfold Fz; ring)
  have tt := tileG_zero_sum D (gDiffG D K S) (S + La + La + La + La + La + Lb + La + La)
    (subGN K (List.drop 8 VG)) (fun h h0 _ => by
      rw [hg, Hpw_right hR0 hW2 hW2' (by linarith), Hpw_right hR0 hW1 hW1' (by linarith)]; ring)
  rw [t0, t1, t2, t3, t4, t5, t6, t7, tt, hl1_eq, hl2_eq, hR_eq]
  unfold Fz
  ring

/-- Leading `X^3 Y` coefficient in the exact symbolic identity for `D_K`:
`C = ((17 + 8√5) / 20) * (ℓ_a + (√5 - 2) ℓ_b)^2 * (ℓ_a m_b - ℓ_b m_a)`. -/
def C_lead (D : BlockData) : ℝ :=
  ((17 + 8 * s5) / 20) * (D.la + (s5 - 2) * D.lb) ^ 2 * (D.la * m0G D true - D.lb * m0G D false)

def c22 (D : BlockData) : ℝ := {lean_poly(dk_by_xy[(2, 2)], VNAMES_D)}
def c21 (D : BlockData) : ℝ := {lean_poly(dk_by_xy[(2, 1)], VNAMES_D)}
def c13 (D : BlockData) : ℝ := {lean_poly(dk_by_xy[(1, 3)], VNAMES_D)}
def c12 (D : BlockData) : ℝ := {lean_poly(dk_by_xy[(1, 2)], VNAMES_D)}

/-- Exact symbolic polynomial for the aligned window difference `D_K(X, Y)`:
the `X^4` and `X^3` modes vanish identically. -/
def DK_poly (D : BlockData) (X Y : ℝ) : ℝ :=
  C_lead D * X ^ 3 * Y + c22 D * X ^ 2 * Y ^ 2 + c21 D * X ^ 2 * Y +
  c13 D * X * Y ^ 3 + c12 D * X * Y ^ 2

set_option maxHeartbeats 2000000 in
/-- **Exact symbolic identity for `D_K` (Theorem 5.4(3) / Appendix B Step A)**:
valid for all `K : ℕ`, every shift `S : ℝ`, and arbitrary block data `D : BlockData`. -/
theorem window_diff_generic (D : BlockData) (K : ℕ) (S : ℝ) :
    ((planeOffs D (subGN K VG)).map (fun h => gDiffG D K S (S + h))).sum =
      DK_poly D (lam1 ^ K) (lam2 ^ K) := by
  rw [window_diff_generic_formula D K S]
  obtain ⟨hLa, hLb, h0a, h0b, h1a, h1b⟩ := len_mom_closed D K
  unfold LaK LbK
  rw [hLa, hLb, h0a, h0b, h1a, h1b]
  have h5 := s5_sq
  unfold DK_poly C_lead c22 c21 c13 c12 cfLa cfLb cf0a cf0b cf1a cf1b
  generalize D.la = la; generalize D.lb = lb
  generalize m0G D false = m0a; generalize m0G D true = m0b
  generalize m1G D false = m1a; generalize m1G D true = m1b
  generalize lam1 ^ K = X; generalize lam2 ^ K = Y
  linear_combination ({lean_poly(dk_q)}) * h5

/-- Non-vanishing of `C_lead D` whenever the two block types have unequal vertical densities
(`ℓ_a m_b ≠ ℓ_b m_a`). -/
theorem C_lead_ne_zero (D : BlockData) (hne : D.la * m0G D true ≠ D.lb * m0G D false) :
    C_lead D ≠ 0 := by
  unfold C_lead
  have h1 : (0 : ℝ) < (17 + 8 * s5) / 20 := by linarith [s5_bounds.1]
  have h2 : (0 : ℝ) < D.la + (s5 - 2) * D.lb := by
    have hs : (0 : ℝ) < s5 - 2 := by linarith [s5_bounds.1]
    nlinarith [D.hla, D.hlb]
  have h3 : D.la * m0G D true - D.lb * m0G D false ≠ 0 := sub_ne_zero.mpr hne
  exact mul_ne_zero (mul_ne_zero (ne_of_gt h1) (pow_ne_zero 2 (ne_of_gt h2))) h3

/-- **Asymptotic lower bound on `|D_K|`**: whenever `ℓ_a m_b ≠ ℓ_b m_a`, the leading `X^3 Y`
mode strictly dominates all subleading terms for all sufficiently large `K`. -/
theorem DK_asymptotic (D : BlockData) (hne : D.la * m0G D true ≠ D.lb * m0G D false) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀,
      |C_lead D| / 2 * (lam1 ^ K) ^ 3 * lam2 ^ K ≤ |DK_poly D (lam1 ^ K) (lam2 ^ K)| := by
  have hCpos : 0 < |C_lead D| := abs_pos.mpr (C_lead_ne_zero D hne)
  set Mrem : ℝ := |c22 D| + |c21 D| + |c13 D| + |c12 D| + 1
  have hMpos : 0 < Mrem := by positivity
  -- Choose `K₀` so that `(1 / 5 : ℝ) ^ K₀ ≤ |C_lead D| / (2 * Mrem)`
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, (2 * Mrem) / |C_lead D| < (5 : ℝ) ^ K₀ := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * Mrem) / |C_lead D|)
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    have hpow : ∀ m : ℕ, (m : ℝ) ≤ (5 : ℝ) ^ m := by
      intro m; induction m with
      | zero => norm_num
      | succ m ih =>
        have h1 : (1 : ℝ) ≤ (5 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        push_cast; rw [pow_succ]; linarith
    exact hpow n
  refine ⟨K₀, fun K hK => ?_⟩
  set X := lam1 ^ K
  set Y := lam2 ^ K
  have hXpos : 0 < X := pow_pos lam1_pos K
  have hYpos : 0 < Y := pow_pos lam2_pos K
  have hYle1 : Y ≤ 1 := pow_le_one₀ lam2_pos.le lam2_lt_one.le
  have h5leX : (5 : ℝ) ^ K ≤ X := pow_le_pow_left₀ (by norm_num) lam1_gt_five.le K
  have h5K : (5 : ℝ) ^ K₀ ≤ (5 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
  have hX_big : (2 * Mrem) / |C_lead D| < X := lt_of_lt_of_le (lt_of_lt_of_le hK₀ h5K) h5leX
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5)) h5leX
  -- Bound the four subleading terms by `Mrem * X^2 * Y`
  have hrem_le :
      |c22 D * X ^ 2 * Y ^ 2 + c21 D * X ^ 2 * Y + c13 D * X * Y ^ 3 + c12 D * X * Y ^ 2| ≤
      Mrem * X ^ 2 * Y := by
    have t1 : |c22 D * X ^ 2 * Y ^ 2| ≤ |c22 D| * X ^ 2 * Y := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg X), abs_of_nonneg (sq_nonneg Y)]
      have hY2 : Y ^ 2 ≤ Y := by nlinarith
      exact mul_le_mul_of_nonneg_left hY2 (mul_nonneg (abs_nonneg (c22 D)) (sq_nonneg X))
    have t2 : |c21 D * X ^ 2 * Y| ≤ |c21 D| * X ^ 2 * Y := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg X), abs_of_nonneg hYpos.le]
    have t3 : |c13 D * X * Y ^ 3| ≤ |c13 D| * X ^ 2 * Y := by
      rw [abs_mul, abs_mul, abs_of_nonneg hXpos.le, abs_of_nonneg (pow_nonneg hYpos.le 3)]
      have hX2 : X ≤ X ^ 2 := by nlinarith
      have hY3 : Y ^ 3 ≤ Y := by nlinarith [sq_nonneg Y]
      have hXY : X * Y ^ 3 ≤ X ^ 2 * Y := by nlinarith [pow_nonneg hYpos.le 3]
      have := mul_le_mul_of_nonneg_left hXY (abs_nonneg (c13 D))
      linarith
    have t4 : |c12 D * X * Y ^ 2| ≤ |c12 D| * X ^ 2 * Y := by
      rw [abs_mul, abs_mul, abs_of_nonneg hXpos.le, abs_of_nonneg (sq_nonneg Y)]
      have hY2 : Y ^ 2 ≤ Y := by nlinarith
      have hX2 : X ≤ X ^ 2 := by nlinarith
      have hXY : X * Y ^ 2 ≤ X ^ 2 * Y := mul_le_mul hX2 hY2 (sq_nonneg Y) (sq_nonneg X)
      have := mul_le_mul_of_nonneg_left hXY (abs_nonneg (c12 D))
      linarith
    have htri := le_trans (abs_add_le _ _) (add_le_add
      (le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add t1 t2)) t3)) t4)
    have hX2Y : 0 ≤ X ^ 2 * Y := by positivity
    unfold Mrem; nlinarith
  have hM_small : Mrem * X ^ 2 * Y ≤ |C_lead D| / 2 * X ^ 3 * Y := by
    have h1 : 2 * Mrem < |C_lead D| * X := by
      have h0 := (div_lt_iff₀ hCpos).mp hX_big
      linarith
    have hX2Y : 0 ≤ X ^ 2 * Y := by positivity
    nlinarith
  have hrev : |C_lead D * X ^ 3 * Y| -
      |c22 D * X ^ 2 * Y ^ 2 + c21 D * X ^ 2 * Y + c13 D * X * Y ^ 3 + c12 D * X * Y ^ 2| ≤
      |DK_poly D X Y| := by
    have htri := abs_sub_abs_le_abs_sub (C_lead D * X ^ 3 * Y)
      (-(c22 D * X ^ 2 * Y ^ 2 + c21 D * X ^ 2 * Y + c13 D * X * Y ^ 3 + c12 D * X * Y ^ 2))
    rw [abs_neg, sub_neg_eq_add] at htri
    have heq : C_lead D * X ^ 3 * Y +
        (c22 D * X ^ 2 * Y ^ 2 + c21 D * X ^ 2 * Y + c13 D * X * Y ^ 3 + c12 D * X * Y ^ 2) =
        DK_poly D X Y := by unfold DK_poly; ring
    rwa [heq] at htri
  have hlead : |C_lead D * X ^ 3 * Y| = |C_lead D| * X ^ 3 * Y := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hXpos.le 3), abs_of_nonneg hYpos.le]
  linarith

end

end TorquatoStillinger.Generic3D
""")

with open("TorquatoStillinger/Laminate3DGeneric/Window.lean", "w") as f:
    f.write("".join(window_lines))
print("Wrote TorquatoStillinger/Laminate3DGeneric/Window.lean")
