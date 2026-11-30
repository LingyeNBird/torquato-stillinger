module

public import TorquatoStillinger.Laminate3D.Closed

@[expose] public section


/-!
# Two aligned windows and their exact difference

For a window `I = [lo, hi]` of ball centres and radius `R`, the kernel
`H(t) = ∫_I (R² - (y - t)²)_+ dy` is piecewise cubic (`Hpw`). For the two windows `W₁, W₂`
(level-0 data, scaled by `X = λ₁^K` and translated by `S`) whose breakpoints sit on supertile
boundaries of `σ^K(σ²(a))`, the plane sum of `H_{W₂} - H_{W₁}` is exactly

  `λ₂^K λ₁^{2K} ((57 + 25√5) λ₁^K + (1 + √5))`

(`window_diff`), by the closed forms of the supertile moments.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-! ### The kernel -/

def Fz (R z : ℝ) : ℝ := R ^ 2 * z - z ^ 3 / 3

/-- `∫_lo^hi (R² - (y - t)²)_+ dy`, written piecewise (valid when `lo ≤ hi ≤ lo + 2R`). -/
def Hpw (R lo hi t : ℝ) : ℝ :=
  if t ≤ lo - R then 0
  else if t ≤ hi - R then Fz R R - Fz R (lo - t)
  else if t ≤ lo + R then Fz R (hi - t) - Fz R (lo - t)
  else if t ≤ hi + R then Fz R (hi - t) - Fz R (-R)
  else 0

section pieces
variable {R lo hi t : ℝ} (hR : 0 ≤ R) (hlh : lo ≤ hi) (h2R : hi ≤ lo + 2 * R)
include hR hlh h2R

lemma Hpw_left (ht : t ≤ lo - R) : Hpw R lo hi t = 0 := by unfold Hpw; rw [if_pos ht]

lemma Hpw_P1 (h1 : lo - R ≤ t) (h2 : t ≤ hi - R) : Hpw R lo hi t = Fz R R - Fz R (lo - t) := by
  unfold Hpw
  by_cases h : t ≤ lo - R
  · rw [if_pos h, show t = lo - R by linarith, show lo - (lo - R) = R by ring]; ring
  · rw [if_neg h, if_pos h2]

lemma Hpw_P2 (h1 : hi - R ≤ t) (h2 : t ≤ lo + R) : Hpw R lo hi t = Fz R (hi - t) - Fz R (lo - t) := by
  unfold Hpw
  by_cases h : t ≤ lo - R
  · have e1 : t = lo - R := by linarith
    have e2 : hi = lo := by linarith
    rw [if_pos h, e1, e2]; ring
  · rw [if_neg h]
    by_cases h' : t ≤ hi - R
    · rw [if_pos h', show t = hi - R by linarith, show hi - (hi - R) = R by ring]
    · rw [if_neg h', if_pos h2]

lemma Hpw_P3 (h1 : lo + R ≤ t) (h2 : t ≤ hi + R) : Hpw R lo hi t = Fz R (hi - t) - Fz R (-R) := by
  unfold Hpw
  by_cases h : t ≤ lo - R
  · have : R = 0 := by linarith
    rw [if_pos h, show t = lo - R by linarith, show hi = lo by linarith, this]; simp [Fz]
  · rw [if_neg h]
    by_cases h' : t ≤ hi - R
    · have e : t = hi - R := by linarith
      have e2 : hi = lo + 2 * R := by linarith
      rw [if_pos h', e, e2]; unfold Fz; ring
    · rw [if_neg h']
      by_cases h'' : t ≤ lo + R
      · rw [if_pos h'', show t = lo + R by linarith, show lo - (lo + R) = -R by ring]
      · rw [if_neg h'', if_pos h2]

lemma Hpw_right (ht : hi + R ≤ t) : Hpw R lo hi t = 0 := by
  unfold Hpw
  by_cases h : t ≤ lo - R
  · rw [if_pos h]
  · rw [if_neg h]
    by_cases h' : t ≤ hi - R
    · have : R = 0 := by linarith
      have e : hi = lo := by linarith
      rw [if_pos h', show t = hi - R by linarith, this, e]; simp [Fz]
    · rw [if_neg h']
      by_cases h'' : t ≤ lo + R
      · have e : hi = lo := by linarith
        rw [if_pos h'', e]; ring
      · rw [if_neg h'']
        by_cases h3 : t ≤ hi + R
        · rw [if_pos h3, show t = hi + R by linarith, show hi - (hi + R) = -R by ring, sub_self]
        · rw [if_neg h3]

end pieces

/-! ### Tile sums -/

lemma ellP_pos (x : Bool) : 0 < ellP x := by
  cases x <;> simp [ellP] <;> have := s5_bounds <;> linarith [this.1]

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

/-- `ℓ_a = 2 + √5`. -/
def laP : ℝ := 2 + s5
/-- Level-0 radius `R₀ = (4 ℓ_a + 1)/2`. -/
def R0P : ℝ := (4 * laP + 1) / 2
/-- Level-0 lower ends of the two centre windows (`W₂ = W₁ + ℓ_a`); both have length `ℓ_a`. -/
def lo1P : ℝ := laP + R0P
def lo2P : ℝ := 2 * laP + R0P

/-- The level-0 word `σ²(a)`. -/
def VP : List Bool := subPN 2 [false]

lemma VP_eq : VP = [false] ++ ([false] ++ ([false] ++ ([false] ++ ([false] ++ ([true] ++ ([false] ++
    ([false] ++ VP.drop 8))))))) := by decide

/-- Kernel difference of the two windows at level `K`, translated by `S`. -/
def gDiff (K : ℕ) (S t : ℝ) : ℝ :=
  Hpw (lamA ^ K * R0P) (S + lamA ^ K * lo2P) (S + lamA ^ K * lo2P + lamA ^ K * laP) t -
    Hpw (lamA ^ K * R0P) (S + lamA ^ K * lo1P) (S + lamA ^ K * lo1P + lamA ^ K * laP) t

set_option maxHeartbeats 8000000 in
/-- **Exact difference of the two window sums.** -/
theorem window_diff (K : ℕ) (S : ℝ) :
    ∑ i ∈ range (subPN K VP).length, gDiff K S (S + lenP ((subPN K VP).take i)) =
      lamB ^ K * (lamA ^ K) ^ 2 * ((57 + 25 * s5) * lamA ^ K + (1 + s5)) := by
  have h5 := s5_sq
  have hs5 := s5_bounds
  obtain ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b⟩ := mom_closed K
  have hX : 0 < lamA ^ K := pow_pos (by unfold lamA; linarith [hs5.1]) K
  set X := lamA ^ K with hXdef
  set Y := lamB ^ K with hYdef
  have hla : 0 < laP := by unfold laP; linarith [hs5.1]
  have hLa : lenP (subPN K [false]) = X * laP := by rw [lenP_subPN]; simp [lenP, ellP, laP, X]
  have hLb : lenP (subPN K [true]) = X * 1 := by rw [lenP_subPN]; simp [lenP, ellP, X]
  rw [VP_eq]
  simp only [subPN_append]
  -- split the sum tile by tile
  rw [sumP_shift_append, sumP_shift_append, sumP_shift_append, sumP_shift_append, sumP_shift_append,
    sumP_shift_append, sumP_shift_append, sumP_shift_append]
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
  have b1 : l1 - R = S + X * laP := by simp only [l1, hR, lo1P]; ring
  have b2 : l1 + X * laP - R = S + 2 * (X * laP) := by simp only [l1, hR, lo1P]; ring
  have b3 : l1 + R = S + 5 * (X * laP) + X * 1 := by simp only [l1, hR, lo1P, R0P]; ring
  have b4 : l1 + X * laP + R = S + 6 * (X * laP) + X * 1 := by simp only [l1, hR, lo1P, R0P]; ring
  have c1 : l2 - R = S + 2 * (X * laP) := by simp only [l2, hR, lo2P]; ring
  have c2 : l2 + X * laP - R = S + 3 * (X * laP) := by simp only [l2, hR, lo2P]; ring
  have c3 : l2 + R = S + 6 * (X * laP) + X * 1 := by simp only [l2, hR, lo2P, R0P]; ring
  have c4 : l2 + X * laP + R = S + 7 * (X * laP) + X * 1 := by simp only [l2, hR, lo2P, R0P]; ring
  have hXla : 0 < X * laP := mul_pos hX hla
  -- tile 0 and the tail vanish
  have t0 := tileP_zero (gDiff K S) S (subPN K [false]) (fun h h0 h1 => by
    rw [hLa] at h1; unfold gDiff
    rw [Hpw_left hR0 hW2 hW2' (by linarith), Hpw_left hR0 hW1 hW1' (by linarith)]; ring)
  have hg : ∀ t, gDiff K S t = Hpw R l2 (l2 + X * laP) t - Hpw R l1 (l1 + X * laP) t := fun t => rfl
  have t1 := tileP_sum (gDiff K S) (S + X * laP) (subPN K [false]) ((0 : ℝ) - (Fz R R - Fz R (l1 - (S + X * laP)))) ((0 : ℝ) - (R ^ 2 - (l1 - (S + X * laP)) ^ 2)) ((0 : ℝ) - (l1 - (S + X * laP))) ((0 : ℝ) - (-1 / 3 : ℝ)) (fun h h0 h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_left hR0 hW2 hW2' (by linarith), Hpw_P1 hR0 hW1 hW1' (by linarith) (by linarith)]
    unfold Fz; ring)
  have t2 := tileP_sum (gDiff K S) (S + X * laP + X * laP) (subPN K [false]) ((Fz R R - Fz R (l2 - (S + X * laP + X * laP))) - (Fz R (l1 + X * laP - (S + X * laP + X * laP)) - Fz R (l1 - (S + X * laP + X * laP)))) ((R ^ 2 - (l2 - (S + X * laP + X * laP)) ^ 2) - ((l1 + X * laP - (S + X * laP + X * laP)) ^ 2 - (l1 - (S + X * laP + X * laP)) ^ 2)) ((l2 - (S + X * laP + X * laP)) - (-((l1 + X * laP - (S + X * laP + X * laP)) - (l1 - (S + X * laP + X * laP))))) ((-1 / 3 : ℝ) - (0 : ℝ)) (fun h h0 h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_P1 hR0 hW2 hW2' (by linarith) (by linarith), Hpw_P2 hR0 hW1 hW1' (by linarith) (by linarith)]
    unfold Fz; ring)
  have t3 := tileP_sum (gDiff K S) (S + X * laP + X * laP + X * laP) (subPN K [false]) ((Fz R (l2 + X * laP - (S + X * laP + X * laP + X * laP)) - Fz R (l2 - (S + X * laP + X * laP + X * laP))) - (Fz R (l1 + X * laP - (S + X * laP + X * laP + X * laP)) - Fz R (l1 - (S + X * laP + X * laP + X * laP)))) (((l2 + X * laP - (S + X * laP + X * laP + X * laP)) ^ 2 - (l2 - (S + X * laP + X * laP + X * laP)) ^ 2) - ((l1 + X * laP - (S + X * laP + X * laP + X * laP)) ^ 2 - (l1 - (S + X * laP + X * laP + X * laP)) ^ 2)) ((-((l2 + X * laP - (S + X * laP + X * laP + X * laP)) - (l2 - (S + X * laP + X * laP + X * laP)))) - (-((l1 + X * laP - (S + X * laP + X * laP + X * laP)) - (l1 - (S + X * laP + X * laP + X * laP))))) ((0 : ℝ) - (0 : ℝ)) (fun h h0 h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_P2 hR0 hW2 hW2' (by linarith) (by linarith), Hpw_P2 hR0 hW1 hW1' (by linarith) (by linarith)]
    unfold Fz; ring)
  have t4 := tileP_sum (gDiff K S) (S + X * laP + X * laP + X * laP + X * laP) (subPN K [false]) ((Fz R (l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP)) - Fz R (l2 - (S + X * laP + X * laP + X * laP + X * laP))) - (Fz R (l1 + X * laP - (S + X * laP + X * laP + X * laP + X * laP)) - Fz R (l1 - (S + X * laP + X * laP + X * laP + X * laP)))) (((l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP)) ^ 2 - (l2 - (S + X * laP + X * laP + X * laP + X * laP)) ^ 2) - ((l1 + X * laP - (S + X * laP + X * laP + X * laP + X * laP)) ^ 2 - (l1 - (S + X * laP + X * laP + X * laP + X * laP)) ^ 2)) ((-((l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP)) - (l2 - (S + X * laP + X * laP + X * laP + X * laP)))) - (-((l1 + X * laP - (S + X * laP + X * laP + X * laP + X * laP)) - (l1 - (S + X * laP + X * laP + X * laP + X * laP))))) ((0 : ℝ) - (0 : ℝ)) (fun h h0 h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_P2 hR0 hW2 hW2' (by linarith) (by linarith), Hpw_P2 hR0 hW1 hW1' (by linarith) (by linarith)]
    unfold Fz; ring)
  have t5 := tileP_sum (gDiff K S) (S + X * laP + X * laP + X * laP + X * laP + X * laP) (subPN K [true]) ((Fz R (l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP)) - Fz R (l2 - (S + X * laP + X * laP + X * laP + X * laP + X * laP))) - (Fz R (l1 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP)) - Fz R (l1 - (S + X * laP + X * laP + X * laP + X * laP + X * laP)))) (((l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP)) ^ 2 - (l2 - (S + X * laP + X * laP + X * laP + X * laP + X * laP)) ^ 2) - ((l1 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP)) ^ 2 - (l1 - (S + X * laP + X * laP + X * laP + X * laP + X * laP)) ^ 2)) ((-((l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP)) - (l2 - (S + X * laP + X * laP + X * laP + X * laP + X * laP)))) - (-((l1 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP)) - (l1 - (S + X * laP + X * laP + X * laP + X * laP + X * laP))))) ((0 : ℝ) - (0 : ℝ)) (fun h h0 h1 => by
    rw [hLb] at h1
    rw [hg, Hpw_P2 hR0 hW2 hW2' (by linarith) (by linarith), Hpw_P2 hR0 hW1 hW1' (by linarith) (by linarith)]
    unfold Fz; ring)
  have t6 := tileP_sum (gDiff K S) (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1) (subPN K [false]) ((Fz R (l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1)) - Fz R (l2 - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1))) - (Fz R (l1 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1)) - Fz R (-R))) (((l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1)) ^ 2 - (l2 - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1)) ^ 2) - ((l1 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1)) ^ 2 - R ^ 2)) ((-((l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1)) - (l2 - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1)))) - (-(l1 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1)))) ((0 : ℝ) - (1 / 3 : ℝ)) (fun h h0 h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_P2 hR0 hW2 hW2' (by linarith) (by linarith), Hpw_P3 hR0 hW1 hW1' (by linarith) (by linarith)]
    unfold Fz; ring)
  have t7 := tileP_sum (gDiff K S) (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1 + X * laP) (subPN K [false]) ((Fz R (l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1 + X * laP)) - Fz R (-R)) - (0 : ℝ)) (((l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1 + X * laP)) ^ 2 - R ^ 2) - (0 : ℝ)) ((-(l2 + X * laP - (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1 + X * laP))) - (0 : ℝ)) ((1 / 3 : ℝ) - (0 : ℝ)) (fun h h0 h1 => by
    rw [hLa] at h1
    rw [hg, Hpw_P3 hR0 hW2 hW2' (by linarith) (by linarith), Hpw_right hR0 hW1 hW1' (by linarith)]
    unfold Fz; ring)
  have tt := tileP_zero (gDiff K S) (S + X * laP + X * laP + X * laP + X * laP + X * laP + X * 1 + X * laP + X * laP) (subPN K (List.drop 8 VP)) (fun h h0 _ => by
    rw [hg, Hpw_right hR0 hW2 hW2' (by linarith), Hpw_right hR0 hW1 hW1' (by linarith)]; ring)
  rw [t0, t1, t2, t3, t4, t5, t6, t7, tt]
  rw [h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, hLa, hLb]
  clear_value X Y R l1 l2
  subst hR hl1 hl2
  simp only [cf0a, cf0b, cf1a, cf1b, cf2a, cf2b, cf3a, cf3b, Fz, laP, R0P, lo1P, lo2P, rhoP]
  linear_combination ((1 / 5 : ℝ) * s5 ^ 2 * X ^ 3 * Y + (3 / 2 : ℝ) * s5 * X ^ 3 * Y + (7 / 10 : ℝ) * s5 * X ^ 3 + (3 / 10 : ℝ) * s5 * X ^ 2 * Y + (46 / 5 : ℝ) * X ^ 3 * Y + (7 / 5 : ℝ) * X ^ 3 + (-2 / 5 : ℝ) * X ^ 2 * Y) * h5

end

end TorquatoStillinger
