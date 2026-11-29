"""Generate TorquatoStillinger/NonPisot/Certificates.lean (exact-rational per-letter certificates).

Mirrors CertBase.lean: u_bounds, termB_ge/termA_ge (plus), termB_le/termA_le (minus), step_ge/step_le.
"""
from fractions import Fraction as F
import math, sys

PA = (F(9019331765, 10**9), F(9019331771, 10**9)); PB = (F(3521040722, 10**9), F(3521040724, 10**9))
QA, QB = F(5), F(3)
PSIB = (F(224141182, 10**9), F(224141183, 10**9)); PSIA = (F(-350008296, 10**9), F(-350008293, 10**9))
KT = F(623286516, 10**9)
EPS0, ETA, R = F(1, 10**4), F(1, 20), 60
MARGIN = F(3, 10)
p = {"a": PA, "b": PB}; qb = {"a": QA, "b": QB}
lit = {"a": "false", "b": "true"}
plem = {"a": "pLen_false_b", "b": "pLen_true_b"}; qlem = {"a": "qLen_false_abs", "b": "qLen_true_abs"}

def fr(x):  # Lean literal for a Fraction
    x = F(x)
    if x.denominator == 1: return f"({x.numerator} : ℝ)"
    return f"(({x.numerator} : ℝ) / {x.denominator})"

def floor_to(x, d): return F(math.floor(x * d), d)
def ceil_to(x, d): return F(math.ceil(x * d), d)
def sqrt_floor(x, d=10**4):
    if x <= 0: return F(0)
    s = F(math.isqrt(int(x * d * d)), d)
    while s * s > x: s -= F(1, d)
    return s
def sqrt_ceil(x, d=10**4):
    if x <= 0: return F(0)
    s = F(math.isqrt(int(x * d * d)) + 1, d)
    assert s * s >= x
    return s

def gen(name, word, y0, sign):
    n = len(word)
    Plo = [F(0)]; Phi = [F(0)]; Qb = [F(0)]
    for ch in word:
        Plo.append(Plo[-1] + p[ch][0]); Phi.append(Phi[-1] + p[ch][1]); Qb.append(Qb[-1] + qb[ch])
    terms = []
    for l, ch in enumerate(word):
        lo_e = Plo[l] + p[ch][0] - EPS0 * (Qb[l] + qb[ch]) - y0 - ETA
        hi_e = Phi[l] + p[ch][1] + EPS0 * (Qb[l] + qb[ch]) - y0 + ETA
        lo, hi = floor_to(lo_e, 10**6), ceil_to(hi_e, 10**6)
        coeff_pos = (ch == "b") if sign > 0 else (ch == "a")   # need lower bound on sqrt
        if coeff_pos:
            s = sqrt_floor(3600 - max(lo * lo, hi * hi))
            c = PSIB[0] if (ch == "b") else PSIA[1]
            terms.append(("low", ch, lo, hi, s, c, c * s))
        else:
            if lo > 0: m, mk = lo * lo, "lo"
            elif hi < 0: m, mk = hi * hi, "hi"
            else: m, mk = F(0), "zero"
            S = sqrt_ceil(3600 - m) if mk != "zero" else F(60)
            c = PSIA[0] if (ch == "a") else PSIB[1]
            terms.append(("up", ch, lo, hi, S, c, c * S, m, mk))
    V = [F(0)] * (n + 1)
    for l in range(n - 1, -1, -1): V[l] = V[l + 1] + terms[l][6]
    target = R * (2 * KT + MARGIN)
    ok = (V[0] >= target) if sign > 0 else (V[0] <= -target)
    print(f"-- {name}: V0 = {float(V[0]):.6f}, target {'+' if sign>0 else '-'}{float(target):.6f}, ok={ok}", file=sys.stderr)
    assert ok
    wl = "[" + ", ".join(lit[c] for c in word) + "]"
    rel = "≤" ; step = "step_ge" if sign > 0 else "step_le"
    out = []
    stmt = (f"(2 / L) * {fr(V[0])} ≤ MTn 60 {fr(y0)} {wl} 0 0 ε δ" if sign > 0
            else f"MTn 60 {fr(y0)} {wl} 0 0 ε δ ≤ (2 / L) * {fr(V[0])}")
    hyp = f"(ε δ : ℝ) (hε : |ε| ≤ {fr(EPS0)}) (hδ : |δ| ≤ {fr(ETA)})"
    def suffix(l): return "[" + ", ".join(lit[c] for c in word[l:]) + "]"
    def concl(l, P="P", Q="Q"):
        return (f"(2 / L) * {fr(V[l])} ≤ MTn 60 {fr(y0)} {suffix(l)} {P} {Q} ε δ" if sign > 0
                else f"MTn 60 {fr(y0)} {suffix(l)} {P} {Q} ε δ ≤ (2 / L) * {fr(V[l])}")
    out.append(f"lemma {name}_H{n} {hyp} : ∀ P Q : ℝ, {fr(Plo[n])} ≤ P → P ≤ {fr(Phi[n])} → |Q| ≤ {fr(Qb[n])} →\n      {concl(n)} := by")
    out.append(f"  intro P Q _ _ _; rw [MTn_nil]; simp\n")
    for l in range(n - 1, -1, -1):
        t = terms[l]; ch = t[1]; x = lit[ch]
        out.append(f"set_option maxHeartbeats 1000000 in\nlemma {name}_H{l} {hyp} : ∀ P Q : ℝ, {fr(Plo[l])} ≤ P → P ≤ {fr(Phi[l])} → |Q| ≤ {fr(Qb[l])} →\n      {concl(l)} := by")
        out.append(f"    intro P Q h1 h2 h3")
        out.append(f"    have hu := u_bounds {x} P Q ε δ {fr(y0)} {fr(Plo[l])} {fr(Phi[l])} {fr(Qb[l])} {fr(EPS0)} {fr(ETA)} "
                   f"_ _ _ h1 h2 h3 hε hδ {plem[ch]} {qlem[ch]} (by norm_num)")
        u = f"(P + pLen {x} + ε * (Q + qLen {x}) - {fr(y0)} - δ)"
        if t[0] == "low":
            lo, hi, s = t[2], t[3], t[4]
            lem = ("termB_ge" if ch == "b" else "termA_le")
            if s == 0:
                lem0 = "termB_ge0" if ch == "b" else "termA_le0"
                out.append(f"    have ht := {lem0} {u}")
            else:
                out.append(f"    have ht := {lem} {u} {fr(lo)} {fr(hi)} {fr(s)} (by linarith [hu.1]) (by linarith [hu.2]) (by norm_num) (by norm_num) (by norm_num)")
        else:
            lo, hi, S, m, mk = t[2], t[3], t[4], t[7], t[8]
            lem = ("termA_ge" if ch == "a" else "termB_le")
            if mk == "lo": hm = f"(by nlinarith [hu.1, hu.2])"
            elif mk == "hi": hm = f"(by nlinarith [hu.1, hu.2])"
            else: hm = "(sq_nonneg _)"
            out.append(f"    have ht := {lem} {u} {fr(m)} {fr(S)} {hm} (by norm_num) (by norm_num)")
        out.append(f"    have hp := {plem[ch]}; have hq := {qlem[ch]}")
        out.append(f"    have hr := {name}_H{l+1} ε δ hε hδ (P + pLen {x}) (Q + qLen {x}) (by linarith [hp.1]) (by linarith [hp.2])\n"
                   f"      (le_trans (abs_add_le _ _) (by linarith))")
        out.append(f"    have hs := {step} {x} {suffix(l+1)} P Q ε δ {fr(y0)} _ _ ht hr")
        out.append(f"    linarith\n")
    out.append(f"theorem {name}_chain {hyp} :\n    {stmt} := by")
    out.append(f"  have := {name}_H0 ε δ hε hδ 0 0 (by norm_num) (by norm_num) (by simp)")
    out.append(f"  simpa using this")
    thm = (f"\n/-- {name}: {'lower' if sign>0 else 'upper'} bound beating `60 (2K̃ + 3/10)`. -/\n"
           f"theorem {name} (ε δ : ℝ) (hε : |ε| ≤ {fr(EPS0)}) (hδ : |δ| ≤ {fr(ETA)}) :\n    ")
    if sign > 0:
        thm += (f"(2 / L) * (60 * (2 * Ktilde + 3 / 10)) ≤ MTn 60 {fr(y0)} {wl} 0 0 ε δ := by\n"
                f"  have h := {name}_chain ε δ hε hδ\n  have hK := Ktilde_le\n  have hL := two_div_L_pos\n"
                f"  have : (2 / L) * (60 * (2 * Ktilde + 3 / 10)) ≤ (2 / L) * {fr(V[0])} :=\n"
                f"    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hL)\n  linarith")
    else:
        thm += (f"MTn 60 {fr(y0)} {wl} 0 0 ε δ ≤ -((2 / L) * (60 * (2 * Ktilde + 3 / 10))) := by\n"
                f"  have h := {name}_chain ε δ hε hδ\n  have hK := Ktilde_le\n  have hL := two_div_L_pos\n"
                f"  have : (2 / L) * {fr(V[0])} ≤ -((2 / L) * (60 * (2 * Ktilde + 3 / 10))) := by\n"
                f"    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hL)\n  linarith")
    return "\n".join(out) + "\n" + thm + "\n"

header = """import TorquatoStillinger.NonPisot.CertBase

/-!
# Finite certificates (generated by `scripts/gen_certificates.py`; do not edit by hand)

For all `|ε| ≤ 10⁻⁴` and `|δ| ≤ 1/20`:
* `certPlus`:  `MTn 60 (7355/100) w₊ 0 0 ε δ ≥ (2/L) · 60 (2K̃ + 3/10)`,
* `certMinus`: `MTn 60 (654/10)  w₋ 0 0 ε δ ≤ -(2/L) · 60 (2K̃ + 3/10)`,
with `w₊ = aabbbbabbbbabbbbabbbbabbbbaa`, `w₋ = bbbaaaaabbbbaaaaabbbb`.
-/

namespace TorquatoStillinger

noncomputable section

"""
body = gen("certPlus", "aabbbbabbbbabbbbabbbbabbbbaa", F(7355, 100), +1)
body += "\n" + gen("certMinus", "bbbaaaaabbbbaaaaabbbb", F(654, 10), -1)
open("TorquatoStillinger/NonPisot/Certificates.lean", "w").write(header + body + "\nend\n\nend TorquatoStillinger\n")
