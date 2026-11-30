module

public import TorquatoStillinger.Pisot.Periodic
public import TorquatoStillinger.NonPisot.PackingRepetitive

@[expose] public section


/-!
# Hyperuniformity is not a local property of strictly jammed packings

**Theorem (`local_indistinguishability`).** For every radius `ρ` there is a *periodic* slab order
`ω₁` such that `Sigma7Packing ω₁` and the non-Pisot packing `Sigma7Packing omegaSub`

* are both infinite, non-overlapping, uniformly saturated and strictly jammed,
* have **the same `ρ`-patches**: every `ρ`-box patch of either packing occurs, as an exact
  translate, in the other,

while `Sigma7Packing ω₁` is hyperuniform and `Sigma7Packing omegaSub` is not.

So no notion of "defect" defined in terms of local configurations of bounded size can make the
(refined) Torquato–Stillinger conjecture true: such a notion cannot distinguish a perfect
periodic crystal from the non-hyperuniform repetitive packing.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-- `X` has all its `ρ`-box patches occurring (as exact translates) in `X'`. -/
def PatchesIn (ρ : ℝ) (X X' : Set Vec2) : Prop :=
  ∀ c : Vec2, ∃ t : Vec2, ∀ x : Vec2, |x.1 - c.1| ≤ ρ → |x.2 - c.2| ≤ ρ →
    (x ∈ X ↔ (x.1 + t.1, x.2 + t.2) ∈ X')

lemma blockBaseY_shift2 (ω ω' : ℤ → Bool) (k p : ℤ) (n : ℕ)
    (hω : ∀ i : ℕ, i < n → ω' (p + i) = ω (k + i)) (i : ℕ) (hi : i ≤ n) :
    blockBaseY ω' (p + i) - blockBaseY ω' p = blockBaseY ω (k + i) - blockBaseY ω k := by
  rw [blockBaseY_add_sum ω' p i, blockBaseY_add_sum ω k i]
  ring_nf
  apply Finset.sum_congr rfl
  intro i' hi'
  rw [Finset.mem_range] at hi'
  rw [hω i' (by omega)]

/-- Patch transfer between two slab orders sharing a word. -/
lemma patch_transfer2 (ω ω' : ℤ → Bool) (k p : ℤ) (n : ℕ)
    (hω : ∀ i : ℕ, i < n → ω' (p + i) = ω (k + i)) (x : Vec2)
    (hx1 : blockBaseY ω k ≤ x.2) (hx2 : x.2 < blockBaseY ω (k + n))
    (hx : x ∈ Sigma7Packing ω) :
    (x.1 + 0, x.2 + (blockBaseY ω' p - blockBaseY ω k)) ∈ Sigma7Packing ω' := by
  obtain ⟨⟨b, d, l, hl, m⟩, rfl⟩ := hx
  have hy := sitePos_y_in_block ω ⟨b, d, l, hl, m⟩
  simp only at hy
  have hkb : k ≤ b := by
    by_contra hc
    have := blockBaseY_mono ω (show b + 1 ≤ k by omega)
    linarith [hy.2]
  have hbk : b < k + n := by
    by_contra hc
    have := blockBaseY_mono ω (show k + n ≤ b by omega)
    linarith [hy.1]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, b = k + i := ⟨(b - k).toNat, by omega⟩
  have hi : i < n := by omega
  have e1 : ω' (p + i) = ω (k + i) := hω i hi
  have e2 := blockBaseY_shift2 ω ω' k p n hω i hi.le
  refine ⟨⟨p + i, d, l, by rw [e1]; exact hl, m⟩, ?_⟩
  unfold sitePos
  simp only [e1]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext ?_ ?_
    · simp only; ring
    · simp only; linarith
  · simp only [↓reduceIte]
    refine Prod.ext ?_ ?_
    · simp only; ring
    · simp only; linarith

/-- **Word occurrence ⇒ patch occurrence.** -/
theorem patchesIn_of_words (ω ω' : ℤ → Bool) (ρ : ℝ) (_hρ : 0 ≤ ρ) (n : ℕ)
    (hn : 2 * ρ + hB < n * hA)
    (hw : ∀ k : ℤ, ∃ p : ℤ, ∀ i : ℕ, i < n → ω' (p + i) = ω (k + i)) :
    PatchesIn ρ (Sigma7Packing ω) (Sigma7Packing ω') := by
  intro c
  obtain ⟨k, hk1, hk2⟩ := exists_block_of_y ω (c.2 - ρ)
  obtain ⟨p, hp⟩ := hw k
  refine ⟨(0, blockBaseY ω' p - blockBaseY ω k), fun x hx1 hx2 => ?_⟩
  have hx2' := abs_le.mp hx2
  have hk3 : blockBaseY ω (k + 1) ≤ blockBaseY ω k + hB := by
    rw [blockBaseY_succ]; linarith [blockHeight_le_hB (ω k)]
  have hkn := blockBaseY_add_nat_ge ω k n
  have hlo : blockBaseY ω k ≤ x.2 := by linarith
  have hhi : x.2 < blockBaseY ω (k + n) := by linarith
  have hsh := blockBaseY_shift2 ω ω' k p n hp n le_rfl
  constructor
  · intro hx
    have := patch_transfer2 ω ω' k p n hp x hlo hhi hx
    simpa using this
  · intro hx
    have hp' : ∀ i : ℕ, i < n → ω (k + i) = ω' (p + i) := fun i hi => (hp i hi).symm
    have := patch_transfer2 ω' ω p k n hp' (x.1 + 0, x.2 + (blockBaseY ω' p - blockBaseY ω k))
      (by simp only; linarith) (by simp only; linarith) hx
    convert this using 1
    refine Prod.ext ?_ ?_
    · simp
    · simp only; ring

/-! ### A periodic order with the same `n`-words as `omegaSub` -/

lemma emod_add_small (k i q : ℤ) (hq : 0 < q) (hi0 : 0 ≤ i) (hiq : i < q) :
    ((k % q + i < q) ∧ (k + i) % q = k % q + i) ∨ (q ≤ k % q + i ∧ (k + i) % q = k % q + i - q) := by
  have hr0 : 0 ≤ k % q := Int.emod_nonneg _ (ne_of_gt hq)
  have hr1 : k % q < q := Int.emod_lt_of_pos _ hq
  have e : (k + i) % q = (k % q + i) % q := by
    rw [Int.add_emod, Int.emod_eq_of_lt hi0 hiq]
  rcases lt_or_ge (k % q + i) q with h | h
  · left; exact ⟨h, by rw [e, Int.emod_eq_of_lt (by omega) h]⟩
  · right
    refine ⟨h, ?_⟩
    have hx : k % q + i = (k % q + i - q) + q * 1 := by ring
    conv_lhs => rw [e, hx]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Periodization of `omegaSub` with period `q`. -/
def omegaPerOf (q : ℤ) (z : ℤ) : Bool := omegaSub (z % q)

lemma exists_period (n : ℕ) (hn : 1 ≤ n) :
    ∃ q : ℤ, 6250 * (n : ℤ) ≤ q ∧ ∀ i : ℕ, i < n → omegaSub (q + i) = omegaSub i := by
  obtain ⟨p, h1, _, h3⟩ := omegaSub_linearly_repetitive n hn 0 (6250 * n)
  exact ⟨p, by exact_mod_cast h1, fun i hi => by simpa using h3 i hi⟩

lemma periodic_words_in_sub (n : ℕ) (q : ℤ) (hq : 6250 * (n : ℤ) ≤ q) (hn : 1 ≤ n)
    (hrep : ∀ i : ℕ, i < n → omegaSub (q + i) = omegaSub i) :
    ∀ k : ℤ, ∃ p : ℤ, ∀ i : ℕ, i < n → omegaSub (p + i) = omegaPerOf q (k + i) := by
  intro k
  have hq0 : 0 < q := by omega
  refine ⟨k % q, fun i hi => ?_⟩
  unfold omegaPerOf
  have hr0 : 0 ≤ k % q := Int.emod_nonneg _ (ne_of_gt hq0)
  have hr1 : k % q < q := Int.emod_lt_of_pos _ hq0
  rcases emod_add_small k i q hq0 (by omega) (by omega) with ⟨h, e⟩ | ⟨h, e⟩
  · rw [e]
  · rw [e]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, k % q + (i : ℤ) - q = t := ⟨(k % q + i - q).toNat, by omega⟩
    have htn : t < n := by omega
    rw [ht, ← hrep t htn]; congr 1; omega

lemma sub_words_in_periodic (n : ℕ) (q : ℤ) (_hq : 6250 * (n : ℤ) ≤ q) (hn : 1 ≤ n) :
    ∀ k : ℤ, ∃ p : ℤ, ∀ i : ℕ, i < n → omegaPerOf q (p + i) = omegaSub (k + i) := by
  intro k
  obtain ⟨p, h1, h2, h3⟩ := omegaSub_linearly_repetitive n hn k 0
  refine ⟨p, fun i hi => ?_⟩
  unfold omegaPerOf
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact h3 i hi

lemma omegaPerOf_periodic (q : ℤ) (_hq : 0 < q) (z : ℤ) : omegaPerOf q (z + q) = omegaPerOf q z := by
  unfold omegaPerOf; simp

/-! ### Main theorem -/

/-- **Local indistinguishability.** -/
theorem local_indistinguishability (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ ω₁ : ℤ → Bool,
    (∃ q : ℕ, 0 < q ∧ ∀ z, ω₁ (z + q) = ω₁ z) ∧
    IsSpherePacking (Sigma7Packing ω₁) ∧ IsUniformlySaturated (Sigma7Packing ω₁) ∧
    IsStrictlyJammed (Sigma7Packing ω₁) ∧ IsHyperuniformDeterministic (Sigma7Packing ω₁) ∧
    IsSpherePacking (Sigma7Packing omegaSub) ∧ IsUniformlySaturated (Sigma7Packing omegaSub) ∧
    IsStrictlyJammed (Sigma7Packing omegaSub) ∧ ¬ IsHyperuniformDeterministic (Sigma7Packing omegaSub) ∧
    PatchesIn ρ (Sigma7Packing ω₁) (Sigma7Packing omegaSub) ∧
    PatchesIn ρ (Sigma7Packing omegaSub) (Sigma7Packing ω₁) := by
  have hAp := hA_pos
  obtain ⟨n0, hn0⟩ := exists_nat_gt ((2 * ρ + hB) / hA)
  set n := n0 + 1
  have hn1 : 1 ≤ n := by omega
  have hn : 2 * ρ + hB < n * hA := by
    rw [div_lt_iff₀ hAp] at hn0
    have : (n0 : ℝ) ≤ n := by simp only [n]; push_cast; linarith
    nlinarith
  obtain ⟨q, hq, hrep⟩ := exists_period n hn1
  have hq0 : 0 < q := by omega
  refine ⟨omegaPerOf q, ⟨q.toNat, by omega, fun z => ?_⟩, ?_⟩
  · rw [show ((q.toNat : ℕ) : ℤ) = q by omega]; exact omegaPerOf_periodic q hq0 z
  obtain ⟨_, a2, a3, _, a5⟩ := sigma7_family_strictlyJammed_and_saturated (omegaPerOf q)
  obtain ⟨_, b2, b3, _, b5⟩ := sigma7_family_strictlyJammed_and_saturated omegaSub
  refine ⟨a2, a3, a5, ?_, b2, b3, b5, omegaSub_not_hyperuniform, ?_, ?_⟩
  · exact periodic_laminate_hyperuniform (omegaPerOf q) q.toNat (by omega)
      (fun z => by rw [show ((q.toNat : ℕ) : ℤ) = q by omega]; exact omegaPerOf_periodic q hq0 z)
  · exact patchesIn_of_words _ _ ρ hρ n hn (periodic_words_in_sub n q hq hn1 hrep)
  · exact patchesIn_of_words _ _ ρ hρ n hn (sub_words_in_periodic n q hq hn1)

end

end TorquatoStillinger
