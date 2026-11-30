module

public import TorquatoStillinger.Laminate3DQ2.Closed

@[expose] public section


/-!
# Two aligned windows for `a ↦ aaab, b ↦ ab` and their exact difference

Same construction as `Laminate3D/Window.lean`. With `ℓ_a = 1 + √2`, `R₀ = (3ℓ_a + 1)/2` and
windows `W₁ = [R₀, R₀ + ℓ_a]`, `W₂ = W₁ + ℓ_a`, all kernel breakpoints sit on supertile boundaries
of `σ^K(σ²(a))` (`σ²(a) = aaab·aaab·aaab·ab`), and the plane sum of `H_{W₂} - H_{W₁}` is exactly

  `λ₂^K λ₁^{2K} ((4 + 2√2) λ₁^K + √2)`   (`window_diff`).
-/

namespace TorquatoStillinger.Q2

noncomputable section

open Finset

/-! ### Tile sums -/

lemma ellP_pos (x : Bool) : 0 < ellP x := by
  cases x <;> simp [ellP] <;> linarith [s2_pos]

lemma lenP_nonneg (w : List Bool) : 0 ≤ lenP w := by
  unfold lenP
  exact List.sum_nonneg (fun a ha => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; exact (ellP_pos x).le)

lemma lenP_take_le (w : List Bool) (r : ℕ) : lenP (w.take r) ≤ lenP w := by
  conv_rhs => rw [← List.take_append_drop r w]
  rw [lenP_append]; linarith [lenP_nonneg (w.drop r)]

lemma sumP_shift_append (g : ℝ → ℝ) (S : ℝ) (u v : List Bool) :
    ∑ i ∈ range (u ++ v).length, g (S + lenP ((u ++ v).take i)) =
      ∑ i ∈ range u.length, g (S + lenP (u.take i)) +
        ∑ i ∈ range v.length, g ((S + lenP u) + lenP (v.take i)) := by
  have := sumP_take_append (fun t => g (S + t)) u v
  rw [this]; congr 1; apply sum_congr rfl; intro i _; rw [add_assoc]

/-- A tile on which the kernel is a cubic in the distance to the tile start. -/
lemma tileP_sum (g : ℝ → ℝ) (s : ℝ) (w : List Bool) (c0 c1 c2 c3 : ℝ)
    (hg : ∀ h, 0 ≤ h → h ≤ lenP w → g (s + h) = c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3) :
    ∑ i ∈ range w.length, g (s + lenP (w.take i)) =
      c0 * (momP 0 w + rhoP * lenP w ^ 1 / 1) + c1 * (momP 1 w + rhoP * lenP w ^ 2 / 2) +
        c2 * (momP 2 w + rhoP * lenP w ^ 3 / 3) + c3 * (momP 3 w + rhoP * lenP w ^ 4 / 4) := by
  rw [sum_congr rfl (fun i _ => hg _ (lenP_nonneg _) (lenP_take_le w i))]
  unfold momP
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, pow_zero, mul_one]
  push_cast; ring

lemma tileP_zero (g : ℝ → ℝ) (s : ℝ) (w : List Bool)
    (hg : ∀ h, 0 ≤ h → h ≤ lenP w → g (s + h) = 0) :
    ∑ i ∈ range w.length, g (s + lenP (w.take i)) = 0 :=
  sum_eq_zero (fun i _ => hg _ (lenP_nonneg _) (lenP_take_le w i))

/-! ### The two windows -/

/-- `ℓ_a = 1 + √2`. -/
def laP : ℝ := 1 + s2
/-- Level-0 radius `R₀ = (3 ℓ_a + 1)/2`. -/
def R0P : ℝ := (3 * laP + 1) / 2
/-- Level-0 lower ends of the two centre windows (`W₂ = W₁ + ℓ_a`); both have length `ℓ_a`. -/
def lo1P : ℝ := R0P
def lo2P : ℝ := laP + R0P

/-- The level-0 word `σ²(a)`. -/
def VP : List Bool := subPN 2 [false]

lemma VP_eq : VP = [false] ++ ([false] ++ ([false] ++ ([true] ++ ([false] ++ ([false] ++
    VP.drop 6))))) := by decide

/-- Kernel difference of the two windows at level `K`, translated by `S`. -/
def gDiff (K : ℕ) (S t : ℝ) : ℝ :=
  Hpw (lamA ^ K * R0P) (S + lamA ^ K * lo2P) (S + lamA ^ K * lo2P + lamA ^ K * laP) t -
    Hpw (lamA ^ K * R0P) (S + lamA ^ K * lo1P) (S + lamA ^ K * lo1P + lamA ^ K * laP) t

set_option maxHeartbeats 8000000 in
/-- **Exact difference of the two window sums.** -/
theorem window_diff (K : ℕ) (S : ℝ) :
    ∑ i ∈ range (subPN K VP).length, gDiff K S (S + lenP ((subPN K VP).take i)) =
      lamB ^ K * (lamA ^ K) ^ 2 * ((4 + 2 * s2) * lamA ^ K + s2) := by
  have h5 := s2_sq
  have hs2 := s2_pos
  obtain ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b⟩ := mom_closed K
  have hX : 0 < lamA ^ K := pow_pos (by unfold lamA; linarith) K
  set X := lamA ^ K with hXdef
  set Y := lamB ^ K with hYdef
  have hla : 0 < laP := by unfold laP; linarith
  have hLa : lenP (subPN K [false]) = X * laP := by rw [lenP_subPN]; simp [lenP, ellP, laP, X]
  have hLb : lenP (subPN K [true]) = X * 1 := by rw [lenP_subPN]; simp [lenP, ellP, X]
  rw [VP_eq]
  simp only [subPN_append]
  -- split the sum tile by tile
  rw [sumP_shift_append, sumP_shift_append, sumP_shift_append, sumP_shift_append, sumP_shift_append,
    sumP_shift_append]
  rw [hLa, hLb]
  set R := X * R0P with hR
  have hR0 : 0 ≤ R := by unfold R0P at hR; rw [hR]; positivity
  -- window parameters
  set l1 := S + X * lo1P with hl1
  set l2 := S + X * lo2P with hl2
  have hW1 : l1 ≤ l1 + X * laP := by nlinarith
  have hW2 : l2 ≤ l2 + X * laP := by nlinarith
  have hW1' : l1 + X * laP ≤ l1 + 2 * R := by rw [hR]; unfold R0P; nlinarith
  have hW2' : l2 + X * laP ≤ l2 + 2 * R := by rw [hR]; unfold R0P; nlinarith
  -- breakpoints in terms of tile starts
  have b1 : l1 - R = S := by simp only [l1, hR, lo1P]; ring
  have b2 : l1 + X * laP - R = S + X * laP := by simp only [l1, hR, lo1P]; ring
  have b3 : l1 + R = S + 3 * (X * laP) + X * 1 := by simp only [l1, hR, lo1P, R0P]; ring
  have b4 : l1 + X * laP + R = S + 4 * (X * laP) + X * 1 := by simp only [l1, hR, lo1P, R0P]; ring
  have c1 : l2 - R = S + X * laP := by simp only [l2, hR, lo2P]; ring
  have c2 : l2 + X * laP - R = S + 2 * (X * laP) := by simp only [l2, hR, lo2P]; ring
  have c3 : l2 + R = S + 4 * (X * laP) + X * 1 := by simp only [l2, hR, lo2P, R0P]; ring
  have c4 : l2 + X * laP + R = S + 5 * (X * laP) + X * 1 := by simp only [l2, hR, lo2P, R0P]; ring
  have hXla : 0 < X * laP := mul_pos hX hla
  -- generic evaluation of the two kernels on a tile
  have hg : ∀ t, gDiff K S t = Hpw R l2 (l2 + X * laP) t - Hpw R l1 (l1 + X * laP) t := fun t => rfl
  have t1 := tileP_sum (gDiff K S) (S) (subPN K [false]) ((0 : ℝ) - (Fz R R - Fz R (l1 - (S)))) ((0 : ℝ) - (R ^ 2 - (l1 - (S)) ^ 2)) ((0 : ℝ) - (l1 - (S))) ((0 : ℝ) - (-1 / 3 : ℝ)) (fun h h0 h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_left hR0 hW2 hW2' (by linarith), Hpw_P1 hR0 hW1 hW1' (by linarith) (by linarith)]
    unfold Fz; ring)
  have t2 := tileP_sum (gDiff K S) (S + X * laP) (subPN K [false]) ((Fz R R - Fz R (l2 - (S + X * laP))) - (Fz R (l1 + X * laP - (S + X * laP)) - Fz R (l1 - (S + X * laP)))) ((R ^ 2 - (l2 - (S + X * laP)) ^ 2) - ((l1 + X * laP - (S + X * laP)) ^ 2 - (l1 - (S + X * laP)) ^ 2)) ((l2 - (S + X * laP)) - (-((l1 + X * laP - (S + X * laP)) - (l1 - (S + X * laP))))) ((-1 / 3 : ℝ) - (0 : ℝ)) (fun h h0 h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_P1 hR0 hW2 hW2' (by linarith) (by linarith), Hpw_P2 hR0 hW1 hW1' (by linarith) (by linarith)]
    unfold Fz; ring)
  have t3 := tileP_sum (gDiff K S) (S + X * laP + X * laP) (subPN K [false]) ((Fz R (l2 + X * laP - (S + X * laP + X * laP)) - Fz R (l2 - (S + X * laP + X * laP))) - (Fz R (l1 + X * laP - (S + X * laP + X * laP)) - Fz R (l1 - (S + X * laP + X * laP)))) (((l2 + X * laP - (S + X * laP + X * laP)) ^ 2 - (l2 - (S + X * laP + X * laP)) ^ 2) - ((l1 + X * laP - (S + X * laP + X * laP)) ^ 2 - (l1 - (S + X * laP + X * laP)) ^ 2)) ((-((l2 + X * laP - (S + X * laP + X * laP)) - (l2 - (S + X * laP + X * laP)))) - (-((l1 + X * laP - (S + X * laP + X * laP)) - (l1 - (S + X * laP + X * laP))))) ((0 : ℝ) - (0 : ℝ)) (fun h h0 h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_P2 hR0 hW2 hW2' (by linarith) (by linarith), Hpw_P2 hR0 hW1 hW1' (by linarith) (by linarith)]
    unfold Fz; ring)
  have t4 := tileP_sum (gDiff K S) (S + X * laP + X * laP + X * laP) (subPN K [true]) ((Fz R (l2 + X * laP - (S + X * laP + X * laP + X * laP)) - Fz R (l2 - (S + X * laP + X * laP + X * laP))) - (Fz R (l1 + X * laP - (S + X * laP + X * laP + X * laP)) - Fz R (l1 - (S + X * laP + X * laP + X * laP)))) (((l2 + X * laP - (S + X * laP + X * laP + X * laP)) ^ 2 - (l2 - (S + X * laP + X * laP + X * laP)) ^ 2) - ((l1 + X * laP - (S + X * laP + X * laP + X * laP)) ^ 2 - (l1 - (S + X * laP + X * laP + X * laP)) ^ 2)) ((-((l2 + X * laP - (S + X * laP + X * laP + X * laP)) - (l2 - (S + X * laP + X * laP + X * laP)))) - (-((l1 + X * laP - (S + X * laP + X * laP + X * laP)) - (l1 - (S + X * laP + X * laP + X * laP))))) ((0 : ℝ) - (0 : ℝ)) (fun h h0 h1 => by
    rw [hLb] at h1
    rw [hg, Hpw_P2 hR0 hW2 hW2' (by linarith) (by linarith), Hpw_P2 hR0 hW1 hW1' (by linarith) (by linarith)]
    unfold Fz; ring)
  have t5 := tileP_sum (gDiff K S) (S + X * laP + X * laP + X * laP + X * 1) (subPN K [false]) ((Fz R (l2 + X * laP - (S + X * laP + X * laP + X * laP + X * 1)) - Fz R (l2 - (S + X * laP + X * laP + X * laP + X * 1))) - (Fz R (l1 + X * laP - (S + X * laP + X * laP + X * laP + X * 1)) - Fz R (-R))) (((l2 + X * laP - (S + X * laP + X * laP + X * laP + X * 1)) ^ 2 - (l2 - (S + X * laP + X * laP + X * laP + X * 1)) ^ 2) - ((l1 + X * laP - (S + X * laP + X * laP + X * laP + X * 1)) ^ 2 - R ^ 2)) ((-((l2 + X * laP - (S + X * laP + X * laP + X * laP + X * 1)) - (l2 - (S + X * laP + X * laP + X * laP + X * 1)))) - (-(l1 + X * laP - (S + X * laP + X * laP + X * laP + X * 1)))) ((0 : ℝ) - (1 / 3 : ℝ)) (fun h h0 h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_P2 hR0 hW2 hW2' (by linarith) (by linarith), Hpw_P3 hR0 hW1 hW1' (by linarith) (by linarith)]
    unfold Fz; ring)
  have t6 := tileP_sum (gDiff K S) (S + X * laP + X * laP + X * laP + X * 1 + X * laP) (subPN K [false]) ((Fz R (l2 + X * laP - (S + X * laP + X * laP + X * laP + X * 1 + X * laP)) - Fz R (-R)) - (0 : ℝ)) (((l2 + X * laP - (S + X * laP + X * laP + X * laP + X * 1 + X * laP)) ^ 2 - R ^ 2) - (0 : ℝ)) ((-(l2 + X * laP - (S + X * laP + X * laP + X * laP + X * 1 + X * laP))) - (0 : ℝ)) ((1 / 3 : ℝ) - (0 : ℝ)) (fun h h0 h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_P3 hR0 hW2 hW2' (by linarith) (by linarith), Hpw_right hR0 hW1 hW1' (by linarith)]
    unfold Fz; ring)
  have tt := tileP_zero (gDiff K S) (S + X * laP + X * laP + X * laP + X * 1 + X * laP + X * laP) (subPN K (List.drop 6 VP)) (fun h h0 _ => by
    rw [hg, Hpw_right hR0 hW2 hW2' (by linarith), Hpw_right hR0 hW1 hW1' (by linarith)]; ring)
  rw [t1, t2, t3, t4, t5, t6, tt]
  rw [h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, hLa, hLb]
  clear_value X Y R l1 l2
  subst hR hl1 hl2
  simp only [cf0a, cf0b, cf1a, cf1b, cf2a, cf2b, cf3a, cf3b, Fz, laP, R0P, lo1P, lo2P, rhoP]
  linear_combination ((-1 / 2 : ℝ) * s2 * X ^ 3 * Y + (1 / 2 : ℝ) * s2 * X ^ 3 + (1 / 2 : ℝ) * s2 * X ^ 2 * Y + (3 / 2 : ℝ) * X ^ 3 * Y + (1 / 2 : ℝ) * X ^ 3 + (-1 / 2 : ℝ) * X ^ 2 * Y) * h5

end

end TorquatoStillinger.Q2
