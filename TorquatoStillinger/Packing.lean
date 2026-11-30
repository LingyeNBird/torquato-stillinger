module

public import TorquatoStillinger.Geometry

@[expose] public section


/-!
# Sphere Packing Property (`IsSpherePacking`) and Injectivity of `Sigma7Packing ω`

We prove that for **every** binary slab sequence `ω : ℤ → Bool`:
1. `sitePos ω` is injective;
2. Distinct sphere centers satisfy `distSq (sitePos ω i) (sitePos ω j) ≥ 1`, so
   `Sigma7Packing ω` is a valid unit-diameter sphere packing (`IsSpherePacking`);
3. `Sigma7Packing ω` is infinite;
4. All bulk triangular bonds (`b1U, b2U, b3U, b1D, b2D, b3D`) and grain-boundary bonds
   (`cPlus, cMinus`) are genuine contacts (`IsContact (Sigma7Packing ω)`).
-/

namespace TorquatoStillinger

/-- Linear ordering index of the slab containing site `i`. -/
def slabOrd {ω : ℤ → Bool} (i : Site ω) : ℤ :=
  2 * i.blk + if i.isD then 1 else 0

/-! ### Same-Slab Non-Overlap via Positive-Definite Integer Quadratic Form -/

private lemma int_sq_ge_one {z : ℤ} (hz : z ≠ 0) : (1 : ℤ) ≤ z ^ 2 := by
  rcases Int.lt_or_gt_of_ne hz with h | h <;> nlinarith

private lemma int_quad_ge_one (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ 7 * (a : ℝ) ^ 2 + 5 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
  have hint : (1 : ℤ) ≤ 7 * a ^ 2 + 5 * a * b + b ^ 2 := by
    have h4 : 4 * (7 * a ^ 2 + 5 * a * b + b ^ 2) = (2 * b + 5 * a) ^ 2 + 3 * a ^ 2 := by ring
    rcases h with ha | hb
    · have ha2 : 1 ≤ a ^ 2 := int_sq_ge_one ha
      nlinarith [sq_nonneg (2 * b + 5 * a)]
    · by_cases ha : a = 0
      · subst ha; have hb2 := int_sq_ge_one hb; nlinarith
      · have ha2 : 1 ≤ a ^ 2 := int_sq_ge_one ha
        nlinarith [sq_nonneg (2 * b + 5 * a)]
  exact_mod_cast hint

private lemma int_quad_neg_ge_one (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ 7 * (a : ℝ) ^ 2 - 5 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
  have h1 := int_quad_ge_one a (-b) (by rcases h with ha | hb; exact Or.inl ha; exact Or.inr (by omega))
  push_cast at h1
  linarith

lemma same_slab_distSq_ge_one {ω : ℤ → Bool} (i j : Site ω)
    (hblk : i.blk = j.blk) (hisD : i.isD = j.isD) (hne : i ≠ j) :
    1 ≤ distSq (sitePos ω i) (sitePos ω j) := by
  have hab : j.horz - i.horz ≠ 0 ∨ (j.layer : ℤ) - (i.layer : ℤ) ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hm, hk⟩
    have hm' : i.horz = j.horz := by omega
    have hk' : i.layer = j.layer := by omega
    cases i; cases j
    simp only at hblk hisD hm' hk'
    subst hblk; subst hisD; subst hm'; subst hk'
    exact hne rfl
  set a : ℤ := j.horz - i.horz
  set b : ℤ := (j.layer : ℤ) - (i.layer : ℤ)
  have hs7 := s7_ne_zero
  cases hd : i.isD
  · -- Both in U-slab
    have hd_j : j.isD = false := by rw [← hisD, hd]
    have hdx : (sitePos ω j).1 - (sitePos ω i).1 = (14 * (a : ℝ) - 5 * (b : ℝ)) / (2 * s7) := by
      unfold sitePos L dx1
      simp only [hd, hd_j, Bool.false_eq_true, ↓reduceIte]
      have ha : (a : ℝ) = (j.horz : ℝ) - (i.horz : ℝ) := by simp [a]
      have hb : (b : ℝ) = (j.layer : ℝ) - (i.layer : ℝ) := by simp [b]
      rw [ha, hb]
      field_simp [hs7]
      rw [s7_sq]; ring
    have hdy : (sitePos ω j).2 - (sitePos ω i).2 = (b : ℝ) * s3 / (2 * s7) := by
      unfold sitePos dy1
      simp only [hd, hd_j, Bool.false_eq_true, ↓reduceIte, hblk]
      have hb : (b : ℝ) = (j.layer : ℝ) - (i.layer : ℝ) := by simp [b]
      rw [hb]; ring
    have hdist : distSq (sitePos ω i) (sitePos ω j) =
        7 * (a : ℝ) ^ 2 - 5 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
      rw [distSq_symm]
      unfold distSq normSq dot vsub
      dsimp only
      rw [hdx, hdy]
      field_simp [hs7]
      rw [s3_sq, s7_sq]; ring
    rw [hdist]
    exact int_quad_neg_ge_one a b hab
  · -- Both in D-slab
    have hd_j : j.isD = true := by rw [← hisD, hd]
    have hdx : (sitePos ω j).1 - (sitePos ω i).1 = (14 * (a : ℝ) + 5 * (b : ℝ)) / (2 * s7) := by
      unfold sitePos L dx1
      simp only [hd, hd_j, ↓reduceIte, hblk]
      have ha : (a : ℝ) = (j.horz : ℝ) - (i.horz : ℝ) := by simp [a]
      have hb : (b : ℝ) = (j.layer : ℝ) - (i.layer : ℝ) := by simp [b]
      rw [ha, hb]
      field_simp [hs7]
      rw [s7_sq]; ring
    have hdy : (sitePos ω j).2 - (sitePos ω i).2 = (b : ℝ) * s3 / (2 * s7) := by
      unfold sitePos dy1
      simp only [hd, hd_j, ↓reduceIte, hblk]
      have hb : (b : ℝ) = (j.layer : ℝ) - (i.layer : ℝ) := by simp [b]
      rw [hb]; ring
    have hdist : distSq (sitePos ω i) (sitePos ω j) =
        7 * (a : ℝ) ^ 2 + 5 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
      rw [distSq_symm]
      unfold distSq normSq dot vsub
      dsimp only
      rw [hdx, hdy]
      field_simp [hs7]
      rw [s3_sq, s7_sq]; ring
    rw [hdist]
    exact int_quad_ge_one a b hab

/-! ### Adjacent-Slab (Grain Boundary) Non-Overlap -/

/-- Exact non-overlap across a single Σ7 grain boundary. -/
private lemma boundary_pair_ge_one (m : ℤ) (a b : ℕ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    (1 : ℝ) ≤ ((m : ℝ) * L + L / 2 + sgn * ((a : ℝ) - (b : ℝ)) * dx1) ^ 2 +
              (sy + ((a : ℝ) + (b : ℝ)) * dy1) ^ 2 := by
  have hs7 := s7_ne_zero
  by_cases hab : 2 ≤ a + b
  · -- Vertical separation alone exceeds 1
    have habR : (2 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hab
    have hdy_ge : 1 ≤ sy + ((a : ℝ) + (b : ℝ)) * dy1 := by
      have h1 : sy + 2 * dy1 ≤ sy + ((a : ℝ) + (b : ℝ)) * dy1 := by
        nlinarith [dy1_pos]
      have h2 : sy + 2 * dy1 = (2 * s6 + s3) / (2 * s7) := by
        unfold sy dy1; field_simp [hs7]; ring
      have h3 : (1 : ℝ) ≤ (2 * s6 + s3) / (2 * s7) := by
        rw [le_div_iff₀ (by linarith [s7_pos])]
        nlinarith [s3_bounds, s6_bounds, s7_bounds]
      linarith
    nlinarith [sq_nonneg ((m : ℝ) * L + L / 2 + sgn * ((a : ℝ) - (b : ℝ)) * dx1)]
  · -- Remaining finite cases: a + b = 0 or a + b = 1
    have hsum : a + b = 0 ∨ a + b = 1 := by omega
    rcases hsum with h0 | h1
    · -- a = 0, b = 0: horizontal distance is |(2m + 1) √7 / 2| ≥ √7 / 2 > 1
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      have hodd : (1 : ℤ) ≤ (2 * m + 1) ^ 2 := int_sq_ge_one (by omega)
      have hoddR : (1 : ℝ) ≤ ((2 * (m : ℝ) + 1) ^ 2) := by exact_mod_cast hodd
      have hdx : ((m : ℝ) * L + L / 2 + sgn * ((0 : ℕ) - (0 : ℕ)) * dx1) ^ 2 =
          7 * (2 * (m : ℝ) + 1) ^ 2 / 4 := by
        unfold L
        simp only [Nat.cast_zero, sub_self, mul_zero, zero_mul, add_zero]
        have : ((m : ℝ) * s7 + s7 / 2) ^ 2 = s7 ^ 2 * (2 * (m : ℝ) + 1) ^ 2 / 4 := by ring
        rw [this, s7_sq]
      rw [hdx]
      nlinarith [sq_nonneg (sy + ((0 : ℕ) + (0 : ℕ)) * dy1)]
    · -- a + b = 1: vertical part gives 6/7, horizontal part gives (7m + c)^2 / 7 ≥ 1/7
      have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast h1
      have hdiff : sgn * ((a : ℝ) - (b : ℝ)) = 1 ∨ sgn * ((a : ℝ) - (b : ℝ)) = -1 := by
        have hcases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hsgn with rfl | rfl <;>
          simp <;> norm_num
      have hy2 : (sy + ((a : ℝ) + (b : ℝ)) * dy1) ^ 2 = 6 / 7 := by
        rw [habR, one_mul, sy_add_dy1]
        field_simp [hs7]
        rw [s6_sq, s7_sq]; ring
      rw [hy2]
      rcases hdiff with hd1 | hd2
      · -- (m * L + L / 2 + dx1)^2 = (7m + 1)^2 / 7 ≥ 1/7
        rw [hd1, one_mul]
        have hdx : ((m : ℝ) * L + L / 2 + dx1) ^ 2 = (7 * (m : ℝ) + 1) ^ 2 / 7 := by
          have : (m : ℝ) * L + L / 2 + dx1 = (7 * (m : ℝ) + 1) / s7 := by
            unfold L dx1; field_simp [hs7]; rw [s7_sq]; ring
          rw [this, div_pow, s7_sq]
        rw [hdx]
        have hint : (1 : ℤ) ≤ (7 * m + 1) ^ 2 := int_sq_ge_one (by omega)
        have hR : (1 : ℝ) ≤ (7 * (m : ℝ) + 1) ^ 2 := by exact_mod_cast hint
        linarith
      · -- (m * L + L / 2 - dx1)^2 = (7m + 6)^2 / 7 ≥ 1/7
        rw [hd2]
        have hdx : ((m : ℝ) * L + L / 2 + (-1) * dx1) ^ 2 = (7 * (m : ℝ) + 6) ^ 2 / 7 := by
          have : (m : ℝ) * L + L / 2 + (-1) * dx1 = (7 * (m : ℝ) + 6) / s7 := by
            unfold L dx1; field_simp [hs7]; rw [s7_sq]; ring
          rw [this, div_pow, s7_sq]
        rw [hdx]
        have hint : (1 : ℤ) ≤ (7 * m + 6) ^ 2 := int_sq_ge_one (by omega)
        have hR : (1 : ℝ) ≤ (7 * (m : ℝ) + 6) ^ 2 := by exact_mod_cast hint
        linarith

/-! ### Vertical Monotonicity Across Slabs -/

/-- Upper bound on the `y`-coordinate of any site in slab `(n, isD)`. -/
lemma sitePos_y_le_slabTop {ω : ℤ → Bool} (i : Site ω) :
    (sitePos ω i).2 ≤
      if i.isD then blockBaseY ω (i.blk + 1) - sy
      else blockBaseY ω i.blk + slabSpan (blockH (ω i.blk)) - sy := by
  have hle : i.layer ≤ blockH (ω i.blk) - 1 := by have := i.hlayer; omega
  have hleR : (i.layer : ℝ) ≤ ((blockH (ω i.blk) - 1 : ℕ) : ℝ) := by exact_mod_cast hle
  cases hd : i.isD
  · unfold sitePos slabSpan
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    nlinarith [dy1_pos]
  · unfold sitePos
    simp only [hd, ↓reduceIte]
    rw [blockBaseY_succ]
    unfold blockHeight slabSpan
    nlinarith [dy1_pos]

/-- Lower bound on the `y`-coordinate of any site in slab `(n, isD)`. -/
lemma slabBase_le_sitePos_y {ω : ℤ → Bool} (i : Site ω) :
    (if i.isD then blockBaseY ω i.blk + slabSpan (blockH (ω i.blk))
     else blockBaseY ω i.blk) ≤ (sitePos ω i).2 := by
  cases hd : i.isD <;> unfold sitePos <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] <;>
    nlinarith [dy1_pos, Nat.cast_nonneg (α := ℝ) i.layer]

/-- Vertical span of any single slab (from `U` to `D` or `D` to next `U`) is at least `2 > 1`. -/
lemma slabSpan_ge_two (b : Bool) : (2 : ℝ) ≤ slabSpan (blockH b) := by
  have h6 : 6 ≤ blockH b := blockH_ge_six b
  rw [slabSpan_formula (blockH b) (by omega)]
  have h4 : (4 : ℝ) ≤ ((blockH b - 2 : ℕ) : ℝ) := by
    have : 4 ≤ blockH b - 2 := by omega
    exact_mod_cast this
  have h1 : 4 * dy1 + s6 / s7 ≤ ((blockH b - 2 : ℕ) : ℝ) * dy1 + s6 / s7 := by
    nlinarith [dy1_pos]
  have h2 : (2 : ℝ) ≤ 4 * dy1 + s6 / s7 := by
    unfold dy1
    have hs7 := s7_ne_zero
    have : 4 * (s3 / (2 * s7)) + s6 / s7 = (2 * s3 + s6) / s7 := by field_simp [hs7]; ring
    rw [this, le_div_iff₀ s7_pos]
    nlinarith [s3_bounds, s6_bounds, s7_bounds]
  linarith

/-- If `slabOrd j ≥ slabOrd i + 2`, then `(sitePos ω j).2 - (sitePos ω i).2 ≥ 1`. -/
lemma far_slab_dy_ge_one {ω : ℤ → Bool} (i j : Site ω) (hfar : slabOrd i + 2 ≤ slabOrd j) :
    1 ≤ (sitePos ω j).2 - (sitePos ω i).2 := by
  have htop := sitePos_y_le_slabTop i
  have hbot := slabBase_le_sitePos_y j
  unfold slabOrd at hfar
  cases hi : i.isD <;> cases hj : j.isD <;>
    simp only [hi, hj, Bool.false_eq_true, ↓reduceIte] at hfar htop hbot
  · -- i in U(n), j in U(m) with n + 1 ≤ m
    have hnm : i.blk + 1 ≤ j.blk := by omega
    have hmono : blockBaseY ω (i.blk + 1) ≤ blockBaseY ω j.blk := blockBaseY_mono ω hnm
    rw [blockBaseY_succ] at hmono
    unfold blockHeight at hmono
    have hsp := slabSpan_ge_two (ω i.blk)
    linarith [sy_pos]
  · -- i in U(n), j in D(m) with n + 1 ≤ m
    have hnm : i.blk + 1 ≤ j.blk := by omega
    have hmono : blockBaseY ω (i.blk + 1) ≤ blockBaseY ω j.blk := blockBaseY_mono ω hnm
    rw [blockBaseY_succ] at hmono
    unfold blockHeight at hmono
    have hsp1 := slabSpan_ge_two (ω i.blk)
    have hsp2 := slabSpan_ge_two (ω j.blk)
    linarith [sy_pos]
  · -- i in D(n), j in U(m) with n + 2 ≤ m
    have hnm : i.blk + 2 ≤ j.blk := by omega
    have hmono : blockBaseY ω (i.blk + 2) ≤ blockBaseY ω j.blk := blockBaseY_mono ω hnm
    have hstep : blockBaseY ω (i.blk + 2) = blockBaseY ω (i.blk + 1) + blockHeight (ω (i.blk + 1)) := by
      have : i.blk + 2 = (i.blk + 1) + 1 := by ring
      rw [this, blockBaseY_succ]
    rw [hstep] at hmono
    unfold blockHeight at hmono
    have hsp := slabSpan_ge_two (ω (i.blk + 1))
    linarith [sy_pos]
  · -- i in D(n), j in D(m) with n + 1 ≤ m
    have hnm : i.blk + 1 ≤ j.blk := by omega
    have hmono : blockBaseY ω (i.blk + 1) ≤ blockBaseY ω j.blk := blockBaseY_mono ω hnm
    have hsp := slabSpan_ge_two (ω j.blk)
    linarith [sy_pos]

/-! ### Main Non-Overlap, Injectivity, and Infinitude Theorems -/

/-- For any `ω : ℤ → Bool`, distinct sites have squared Euclidean distance at least `1`. -/
theorem sitePos_distSq_ge_one (ω : ℤ → Bool) (i j : Site ω) (hne : i ≠ j) :
    1 ≤ distSq (sitePos ω i) (sitePos ω j) := by
  -- Reduce to `slabOrd i ≤ slabOrd j` by symmetry
  suffices hle : ∀ (u v : Site ω), u ≠ v → slabOrd u ≤ slabOrd v →
      1 ≤ distSq (sitePos ω u) (sitePos ω v) by
    rcases le_total (slabOrd i) (slabOrd j) with h | h
    · exact hle i j hne h
    · rw [distSq_symm]; exact hle j i hne.symm h
  intro u v huv hord
  by_cases heq : slabOrd u = slabOrd v
  · -- Same slab
    unfold slabOrd at heq
    have hblk : u.blk = v.blk := by
      cases hu : u.isD <;> cases hv : v.isD <;> simp [hu, hv] at heq <;> omega
    have hisD : u.isD = v.isD := by
      cases hu : u.isD <;> cases hv : v.isD <;> simp [hu, hv, hblk] at heq ⊢ <;> omega
    exact same_slab_distSq_ge_one u v hblk hisD huv
  · by_cases hadj : slabOrd v = slabOrd u + 1
    · -- Adjacent slabs across one grain boundary
      unfold slabOrd at hadj
      cases hu : u.isD <;> cases hv : v.isD <;> simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at hadj
      · omega
      · -- u in U(n), v in D(n)
        have hblk : v.blk = u.blk := by omega
        set H := blockH (ω u.blk)
        set a : ℕ := (H - 1) - u.layer
        set b : ℕ := v.layer
        have ha_eq : ((H - 1 : ℕ) : ℝ) - (u.layer : ℝ) = (a : ℝ) := by
          have : u.layer ≤ H - 1 := by have := u.hlayer; omega
          rw [Nat.cast_sub this]
        have hdx : (sitePos ω v).1 - (sitePos ω u).1 =
            ((v.horz - u.horz : ℤ) : ℝ) * L + L / 2 + 1 * ((a : ℝ) - (b : ℝ)) * dx1 := by
          unfold sitePos
          simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, hblk, Int.cast_sub]
          rw [← ha_eq]; dsimp only [H, b]; ring
        have hdy : (sitePos ω v).2 - (sitePos ω u).2 = sy + ((a : ℝ) + (b : ℝ)) * dy1 := by
          unfold sitePos slabSpan
          simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, hblk]
          rw [← ha_eq]; dsimp only [H, b]; ring
        rw [distSq_symm]
        unfold distSq normSq dot vsub
        dsimp only
        rw [hdx, hdy]
        have h := boundary_pair_ge_one (v.horz - u.horz) a b 1 (Or.inl rfl)
        nlinarith
      · -- u in D(n), v in U(n + 1)
        have hblk : v.blk = u.blk + 1 := by omega
        set H := blockH (ω u.blk)
        set a : ℕ := (H - 1) - u.layer
        set b : ℕ := v.layer
        have ha_eq : ((H - 1 : ℕ) : ℝ) - (u.layer : ℝ) = (a : ℝ) := by
          have : u.layer ≤ H - 1 := by have := u.hlayer; omega
          rw [Nat.cast_sub this]
        have hdx : (sitePos ω v).1 - (sitePos ω u).1 =
            ((v.horz - u.horz - 1 : ℤ) : ℝ) * L + L / 2 + (-1) * ((a : ℝ) - (b : ℝ)) * dx1 := by
          unfold sitePos
          simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, hblk, Int.cast_sub, Int.cast_one]
          rw [← ha_eq]; dsimp only [H, b]; ring
        have hdy : (sitePos ω v).2 - (sitePos ω u).2 = sy + ((a : ℝ) + (b : ℝ)) * dy1 := by
          unfold sitePos
          simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, hblk]
          rw [blockBaseY_succ]
          unfold blockHeight slabSpan
          rw [← ha_eq]; dsimp only [H, b]; ring
        rw [distSq_symm]
        unfold distSq normSq dot vsub
        dsimp only
        rw [hdx, hdy]
        have h := boundary_pair_ge_one (v.horz - u.horz - 1) a b (-1) (Or.inr rfl)
        nlinarith
      · omega
    · -- Separated by at least two slabs
      have hfar : slabOrd u + 2 ≤ slabOrd v := by omega
      have hdy := far_slab_dy_ge_one u v hfar
      rw [distSq_symm]
      unfold distSq normSq dot vsub
      dsimp only
      nlinarith [sq_nonneg ((sitePos ω v).1 - (sitePos ω u).1)]

/-- `sitePos ω` is injective for every `ω : ℤ → Bool`. -/
theorem sitePos_injective (ω : ℤ → Bool) : Function.Injective (sitePos ω) := by
  intro i j hij
  by_contra hne
  have h1 := sitePos_distSq_ge_one ω i j hne
  rw [hij, (distSq_eq_zero_iff _ _).2 rfl] at h1
  linarith

/-- For every `ω : ℤ → Bool`, `Sigma7Packing ω` is a valid unit-diameter sphere packing. -/
theorem sigma7_isSpherePacking (ω : ℤ → Bool) : IsSpherePacking (Sigma7Packing ω) := by
  rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ hpq
  have hij : i ≠ j := fun h => hpq (congrArg (sitePos ω) h)
  exact sitePos_distSq_ge_one ω i j hij

/-- For every `ω : ℤ → Bool`, `Sigma7Packing ω` is infinite. -/
theorem sigma7_infinite (ω : ℤ → Bool) : (Sigma7Packing ω).Infinite := by
  have hinj : Function.Injective (fun m : ℤ =>
      sitePos ω ⟨0, false, 0, by have := blockH_ge_six (ω 0); omega, m⟩) := by
    intro m₁ m₂ h
    have hi := sitePos_injective ω h
    injection hi
  exact Set.infinite_of_injective_forall_mem hinj (fun m => ⟨_, rfl⟩)

/-! ### Contact Lemmas for All Bulk and Boundary Bonds -/

lemma isContact_of_vsub {ω : ℤ → Bool} {i j : Site ω} {e : Vec2}
    (hv : vsub (sitePos ω j) (sitePos ω i) = e) (hn : normSq e = 1) :
    IsContact (Sigma7Packing ω) (sitePos ω i) (sitePos ω j) := by
  refine ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ?_⟩
  rw [distSq_symm]
  unfold distSq
  rw [hv, hn]

lemma isContact_U_b1 (ω : ℤ → Bool) (n : ℤ) (k : ℕ) (hk : k + 1 < blockH (ω n)) (m : ℤ) :
    IsContact (Sigma7Packing ω)
      (sitePos ω ⟨n, false, k, by omega, m⟩)
      (sitePos ω ⟨n, false, k + 1, hk, m⟩) :=
  isContact_of_vsub (sitePos_U_b1 ω n k hk m) normSq_b1U

lemma isContact_U_b2 (ω : ℤ → Bool) (n : ℤ) (k : ℕ) (hk : k + 2 < blockH (ω n)) (m : ℤ) :
    IsContact (Sigma7Packing ω)
      (sitePos ω ⟨n, false, k, by omega, m⟩)
      (sitePos ω ⟨n, false, k + 2, hk, m + 1⟩) :=
  isContact_of_vsub (sitePos_U_b2 ω n k hk m) normSq_b2U

lemma isContact_U_b3 (ω : ℤ → Bool) (n : ℤ) (k : ℕ) (hk : k + 3 < blockH (ω n)) (m : ℤ) :
    IsContact (Sigma7Packing ω)
      (sitePos ω ⟨n, false, k, by omega, m⟩)
      (sitePos ω ⟨n, false, k + 3, hk, m + 1⟩) :=
  isContact_of_vsub (sitePos_U_b3 ω n k hk m) normSq_b3U

lemma isContact_D_b1 (ω : ℤ → Bool) (n : ℤ) (j : ℕ) (hj : j + 1 < blockH (ω n)) (m : ℤ) :
    IsContact (Sigma7Packing ω)
      (sitePos ω ⟨n, true, j, by omega, m⟩)
      (sitePos ω ⟨n, true, j + 1, hj, m⟩) :=
  isContact_of_vsub (sitePos_D_b1 ω n j hj m) normSq_b1D

lemma isContact_D_b2 (ω : ℤ → Bool) (n : ℤ) (j : ℕ) (hj : j + 2 < blockH (ω n)) (m : ℤ) :
    IsContact (Sigma7Packing ω)
      (sitePos ω ⟨n, true, j, by omega, m⟩)
      (sitePos ω ⟨n, true, j + 2, hj, m - 1⟩) :=
  isContact_of_vsub (sitePos_D_b2 ω n j hj m) normSq_b2D

lemma isContact_D_b3 (ω : ℤ → Bool) (n : ℤ) (j : ℕ) (hj : j + 3 < blockH (ω n)) (m : ℤ) :
    IsContact (Sigma7Packing ω)
      (sitePos ω ⟨n, true, j, by omega, m⟩)
      (sitePos ω ⟨n, true, j + 3, hj, m - 1⟩) :=
  isContact_of_vsub (sitePos_D_b3 ω n j hj m) normSq_b3D

lemma isContact_UD_cPlus (ω : ℤ → Bool) (n m : ℤ) :
    IsContact (Sigma7Packing ω)
      (sitePos ω ⟨n, false, blockH (ω n) - 2, by have := blockH_ge_six (ω n); omega, m⟩)
      (sitePos ω ⟨n, true, 0, by have := blockH_ge_six (ω n); omega, m⟩) :=
  isContact_of_vsub (sitePos_UD_cPlus ω n m) normSq_cPlus

lemma isContact_UD_cMinus (ω : ℤ → Bool) (n m : ℤ) :
    IsContact (Sigma7Packing ω)
      (sitePos ω ⟨n, false, blockH (ω n) - 1, by have := blockH_ge_six (ω n); omega, m⟩)
      (sitePos ω ⟨n, true, 1, by have := blockH_ge_six (ω n); omega, m - 1⟩) :=
  isContact_of_vsub (sitePos_UD_cMinus ω n m) normSq_cMinus

lemma isContact_DU_cMinus (ω : ℤ → Bool) (n m : ℤ) :
    IsContact (Sigma7Packing ω)
      (sitePos ω ⟨n, true, blockH (ω n) - 2, by have := blockH_ge_six (ω n); omega, m⟩)
      (sitePos ω ⟨n + 1, false, 0, by have := blockH_ge_six (ω (n + 1)); omega, m⟩) :=
  isContact_of_vsub (sitePos_DU_cMinus ω n m) normSq_cMinus

lemma isContact_DU_cPlus (ω : ℤ → Bool) (n m : ℤ) :
    IsContact (Sigma7Packing ω)
      (sitePos ω ⟨n, true, blockH (ω n) - 1, by have := blockH_ge_six (ω n); omega, m⟩)
      (sitePos ω ⟨n + 1, false, 1, by have := blockH_ge_six (ω (n + 1)); omega, m + 1⟩) :=
  isContact_of_vsub (sitePos_DU_cPlus ω n m) normSq_cPlus

end TorquatoStillinger
