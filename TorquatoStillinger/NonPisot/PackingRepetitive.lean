module

public import TorquatoStillinger.NonPisot.Repetitive
public import TorquatoStillinger.NonPisot.Main

@[expose] public section


/-!
# Repetitivity of the point set `Sigma7Packing omegaSub`

Every block of `Sigma7Packing ω` is a vertical translate (by `Y_n`) of a pattern depending only on
the letter `ω n`, and all blocks share the horizontal period `L`. Hence a recurrence
`ω(p+i) = ω(k+i)` (`i < n`) of the slab sequence transports the points of blocks `k, …, k+n-1`
rigidly onto blocks `p, …, p+n-1`. Combined with `omegaSub_repetitive`, this gives
**Delone-set repetitivity**: for every `R` there is `ρ` such that every `R`-patch (box) of the
packing reappears, as an exact translate, within distance `ρ` of every point of the plane.

`disproof_nonPisot_repetitive` collects the headline: a repetitive, strictly jammed, saturated
packing (whose slab order is linearly repetitive, hence uniquely ergodic) that is not hyperuniform.
-/

namespace TorquatoStillinger

noncomputable section

lemma blockBaseY_shift (ω : ℤ → Bool) (k p : ℤ) (n : ℕ)
    (hω : ∀ i : ℕ, i < n → ω (p + i) = ω (k + i)) (i : ℕ) (hi : i ≤ n) :
    blockBaseY ω (p + i) - blockBaseY ω p = blockBaseY ω (k + i) - blockBaseY ω k := by
  rw [blockBaseY_add_sum ω p i, blockBaseY_add_sum ω k i]
  ring_nf
  apply Finset.sum_congr rfl
  intro i' hi'
  rw [Finset.mem_range] at hi'
  rw [hω i' (by omega)]

/-- **Patch transfer.** A recurrence of the slab word on blocks `k … k+n-1` at `p … p+n-1`
transports every point of the packing with height in `[Y_k, Y_{k+n})` by
`(h L, Y_p - Y_k)` onto a point of the packing, for any `h ∈ ℤ`. -/
lemma patch_transfer (ω : ℤ → Bool) (k p : ℤ) (n : ℕ)
    (hω : ∀ i : ℕ, i < n → ω (p + i) = ω (k + i)) (h : ℤ) (x : Vec2)
    (hx1 : blockBaseY ω k ≤ x.2) (hx2 : x.2 < blockBaseY ω (k + n))
    (hx : x ∈ Sigma7Packing ω) :
    (x.1 + h * L, x.2 + (blockBaseY ω p - blockBaseY ω k)) ∈ Sigma7Packing ω := by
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
  have e1 : ω (p + i) = ω (k + i) := hω i hi
  have e2 := blockBaseY_shift ω k p n hω i hi.le
  refine ⟨⟨p + i, d, l, by rw [e1]; exact hl, m + h⟩, ?_⟩
  unfold sitePos
  simp only [e1]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext ?_ ?_
    · simp only; push_cast; ring
    · simp only; linarith
  · simp only [↓reduceIte]
    refine Prod.ext ?_ ?_
    · simp only; push_cast; ring
    · simp only; linarith

/-- **Delone repetitivity of `Sigma7Packing omegaSub`.** For every `R ≥ 0` there is `ρ` such that
for all centres `c, d` there is a translation `t` moving `c` to within `ρ` of `d` (in each
coordinate) and mapping the `R`-box patch of the packing around `c` exactly onto the packing. -/
theorem omegaSub_packing_repetitive (R : ℝ) (hR : 0 ≤ R) :
    ∃ ρ : ℝ, ∀ c d : Vec2, ∃ t : Vec2,
      |c.1 + t.1 - d.1| ≤ ρ ∧ |c.2 + t.2 - d.2| ≤ ρ ∧
      ∀ x : Vec2, |x.1 - c.1| ≤ R → |x.2 - c.2| ≤ R →
        (x ∈ Sigma7Packing omegaSub ↔ (x.1 + t.1, x.2 + t.2) ∈ Sigma7Packing omegaSub) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * R + hB) / hA)
  have hn' : 2 * R + hB < n * hA := (div_lt_iff₀ hA_pos).mp hn
  obtain ⟨Lr, hLr⟩ := omegaSub_repetitive n
  have hBp := hB_pos
  have hLp := L_pos
  refine ⟨L + R + hB + Lr * hB, fun c d => ?_⟩
  set ω := omegaSub
  obtain ⟨k, hk1, hk2⟩ := exists_block_of_y ω (c.2 - R)
  obtain ⟨m, hm1, hm2⟩ := exists_block_of_y ω d.2
  obtain ⟨p, hp1, hp2, hω⟩ := hLr k m
  set h : ℤ := ⌊(d.1 - c.1) / L⌋
  refine ⟨(h * L, blockBaseY ω p - blockBaseY ω k), ?_, ?_, ?_⟩
  · -- horizontal
    have f1 : (h : ℝ) ≤ (d.1 - c.1) / L := Int.floor_le _
    have f2 : (d.1 - c.1) / L < h + 1 := Int.lt_floor_add_one _
    have g1 : (h : ℝ) * L ≤ d.1 - c.1 := (le_div_iff₀ hLp).mp f1
    have g2 : d.1 - c.1 < (h + 1) * L := (div_lt_iff₀ hLp).mp f2
    rw [abs_le]; simp only; constructor <;> nlinarith [mul_nonneg (le_of_lt hLp) hR]
  · -- vertical
    have hk3 : blockBaseY ω (k + 1) ≤ blockBaseY ω k + hB := by
      rw [blockBaseY_succ]; linarith [blockHeight_le_hB (ω k)]
    have hm3 : blockBaseY ω (m + 1) ≤ blockBaseY ω m + hB := by
      rw [blockBaseY_succ]; linarith [blockHeight_le_hB (ω m)]
    have hpm : blockBaseY ω m ≤ blockBaseY ω p := blockBaseY_mono ω hp1
    have hpm2 := blockBaseY_add_nat_le ω m (p - m).toNat
    rw [show m + ((p - m).toNat : ℤ) = p by omega] at hpm2
    have hcast : (((p - m).toNat : ℕ) : ℝ) ≤ Lr := by
      have : (p - m).toNat ≤ Lr := by omega
      exact_mod_cast this
    have hLrB : ((p - m).toNat : ℝ) * hB ≤ Lr * hB := mul_le_mul_of_nonneg_right hcast hBp.le
    rw [abs_le]; simp only; constructor <;> nlinarith
  · intro x hx1 hx2
    have hx1' := abs_le.mp hx2
    have hk3 : blockBaseY ω (k + 1) ≤ blockBaseY ω k + hB := by
      rw [blockBaseY_succ]; linarith [blockHeight_le_hB (ω k)]
    have hkn := blockBaseY_add_nat_ge ω k n
    have hlo : blockBaseY ω k ≤ x.2 := by linarith
    have hhi : x.2 < blockBaseY ω (k + n) := by linarith
    have hsh := blockBaseY_shift ω k p n hω n le_rfl
    constructor
    · intro hx
      exact patch_transfer ω k p n hω h x hlo hhi hx
    · intro hx
      have hω' : ∀ i : ℕ, i < n → ω (k + i) = ω (p + i) := fun i hi => (hω i hi).symm
      have := patch_transfer ω p k n hω' (-h) (x.1 + h * L, x.2 + (blockBaseY ω p - blockBaseY ω k))
        (by simp only; linarith) (by simp only; linarith) hx
      convert this using 1
      refine Prod.ext ?_ ?_
      · simp only; push_cast; ring
      · simp only; ring

/-- **Headline (repetitive version).** `Sigma7Packing omegaSub` is an infinite, non-overlapping,
uniformly saturated, strictly jammed packing whose slab order is linearly repetitive (so the
hull is minimal and uniquely ergodic) and whose point set is repetitive, yet it is **not**
hyperuniform. -/
theorem disproof_nonPisot_repetitive :
    (Sigma7Packing omegaSub).Infinite ∧
    IsSpherePacking (Sigma7Packing omegaSub) ∧
    IsUniformlySaturated (Sigma7Packing omegaSub) ∧
    IsStrictlyJammed (Sigma7Packing omegaSub) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ k m : ℤ, ∃ p : ℤ, m ≤ p ∧ p + n ≤ m + 6250 * n ∧
      ∀ i : ℕ, i < n → omegaSub (p + i) = omegaSub (k + i)) ∧
    (∀ R : ℝ, 0 ≤ R → ∃ ρ : ℝ, ∀ c d : Vec2, ∃ t : Vec2,
      |c.1 + t.1 - d.1| ≤ ρ ∧ |c.2 + t.2 - d.2| ≤ ρ ∧
      ∀ x : Vec2, |x.1 - c.1| ≤ R → |x.2 - c.2| ≤ R →
        (x ∈ Sigma7Packing omegaSub ↔ (x.1 + t.1, x.2 + t.2) ∈ Sigma7Packing omegaSub)) ∧
    ¬ IsHyperuniformDeterministic (Sigma7Packing omegaSub) := by
  obtain ⟨h1, h2, h3, h4, _, _, h7⟩ := disproof_nonPisot_substitution
  exact ⟨h1, h2, h3, h4, omegaSub_linearly_repetitive, omegaSub_packing_repetitive, h7⟩

end

end TorquatoStillinger
