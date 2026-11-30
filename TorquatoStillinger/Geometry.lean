module

public import TorquatoStillinger.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


/-!
# Geometry of the Σ7 Twin-Slab Sphere Packing Family `Sigma7Packing ω`

For any infinite binary sequence `ω : ℤ → Bool`, we construct an infinite unit-diameter disk
packing `Sigma7Packing ω ⊆ ℝ²` by stacking horizontal twin-crystal blocks along the `y`-axis:
* `ω n = false` (Block A): a `U`-slab of `H = 6` triangular layers glued to a reflected `D`-slab
  of `H = 6` layers across Σ7 symmetric tilt grain boundaries (`12` disks per horizontal period
  `L = √7`, density `ρ_A = 12 / (√3 (4 + 2√2)) ≈ 1.014612`).
* `ω n = true` (Block B): a `U`-slab of `H = 9` triangular layers glued to a reflected `D`-slab
  of `H = 9` layers (`18` disks per period `L = √7`, density `ρ_B = 18 / (√3 (7 + 2√2)) ≈ 1.057372`).

Crucially, every `(U, D)` block returns to horizontal phase `0 mod L`, so blocks of types A and B
stack seamlessly in any order `ω : ℤ → Bool`.
-/

namespace TorquatoStillinger

/-! ### Exact Square-Root Constants and Bounds -/

noncomputable def s2 : ℝ := Real.sqrt 2
noncomputable def s3 : ℝ := Real.sqrt 3
noncomputable def s6 : ℝ := Real.sqrt 6
noncomputable def s7 : ℝ := Real.sqrt 7

lemma s2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
lemma s3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
lemma s6_pos : 0 < s6 := Real.sqrt_pos.mpr (by norm_num)
lemma s7_pos : 0 < s7 := Real.sqrt_pos.mpr (by norm_num)

lemma s2_ne_zero : s2 ≠ 0 := ne_of_gt s2_pos
lemma s3_ne_zero : s3 ≠ 0 := ne_of_gt s3_pos
lemma s6_ne_zero : s6 ≠ 0 := ne_of_gt s6_pos
lemma s7_ne_zero : s7 ≠ 0 := ne_of_gt s7_pos

@[simp] lemma s2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
@[simp] lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
@[simp] lemma s6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
@[simp] lemma s7_sq : s7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)

lemma s2_mul_s2 : s2 * s2 = 2 := by rw [← sq]; exact s2_sq
lemma s3_mul_s3 : s3 * s3 = 3 := by rw [← sq]; exact s3_sq
lemma s6_mul_s6 : s6 * s6 = 6 := by rw [← sq]; exact s6_sq
lemma s7_mul_s7 : s7 * s7 = 7 := by rw [← sq]; exact s7_sq

lemma s2_mul_s3 : s2 * s3 = s6 := by
  unfold s2 s3 s6
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

lemma s2_bounds : (141 : ℝ) / 100 < s2 ∧ s2 < 142 / 100 := by
  constructor <;> nlinarith [s2_sq, s2_pos]

lemma s3_bounds : (173 : ℝ) / 100 < s3 ∧ s3 < 174 / 100 := by
  constructor <;> nlinarith [s3_sq, s3_pos]

lemma s6_bounds : (244 : ℝ) / 100 < s6 ∧ s6 < 245 / 100 := by
  constructor <;> nlinarith [s6_sq, s6_pos]

lemma s7_bounds : (264 : ℝ) / 100 < s7 ∧ s7 < 265 / 100 := by
  constructor <;> nlinarith [s7_sq, s7_pos]

/-! ### Σ7 Lattice Steps, Grain-Boundary Gap, and Unit Contact Vectors -/

/-- Horizontal period `L = √7` along the Σ7 tilt grain boundary. -/
noncomputable def L : ℝ := s7

/-- Horizontal step per triangular layer in a `U`-slab: `dx₁ = -5 / (2√7)`. -/
noncomputable def dx1 : ℝ := -5 / (2 * s7)

/-- Vertical step per triangular layer: `dy₁ = √3 / (2√7)`. -/
noncomputable def dy1 : ℝ := s3 / (2 * s7)

/-- Vertical gap between the top layer of one slab and the bottom layer of the next slab:
`s_y = √6 / √7 - √3 / (2√7)`. -/
noncomputable def sy : ℝ := s6 / s7 - dy1

lemma L_pos : 0 < L := s7_pos
lemma L_ne_zero : L ≠ 0 := s7_ne_zero

lemma dy1_pos : 0 < dy1 := by
  unfold dy1
  exact div_pos s3_pos (by linarith [s7_pos])

lemma sy_add_dy1 : sy + dy1 = s6 / s7 := by
  unfold sy; ring

lemma sy_pos : 0 < sy := by
  unfold sy dy1
  have h1 : s3 < 2 * s6 := by nlinarith [s3_bounds, s6_bounds]
  have h2 : s3 / (2 * s7) < s6 / s7 := by
    rw [div_lt_div_iff₀ (by linarith [s7_pos]) s7_pos]
    nlinarith [s7_pos]
  linarith

lemma sy_gt_dy1 : dy1 < sy := by
  unfold sy dy1
  have h1 : s3 < s6 := by nlinarith [s3_bounds, s6_bounds]
  have h2 : 2 * (s3 / (2 * s7)) < s6 / s7 := by
    have : 2 * (s3 / (2 * s7)) = s3 / s7 := by field_simp [s7_ne_zero]
    rw [this, div_lt_div_iff₀ s7_pos s7_pos]
    nlinarith [s7_pos]
  linarith

/-- Upward unit bond vectors in a `U`-slab. -/
noncomputable def b1U : Vec2 := (-5 / (2 * s7), s3 / (2 * s7))
noncomputable def b2U : Vec2 := (4 / (2 * s7), 2 * s3 / (2 * s7))
noncomputable def b3U : Vec2 := (-1 / (2 * s7), 3 * s3 / (2 * s7))

/-- Upward unit bond vectors in a `D`-slab (horizontal reflection of `U`). -/
noncomputable def b1D : Vec2 := (5 / (2 * s7), s3 / (2 * s7))
noncomputable def b2D : Vec2 := (-4 / (2 * s7), 2 * s3 / (2 * s7))
noncomputable def b3D : Vec2 := (1 / (2 * s7), 3 * s3 / (2 * s7))

/-- Upward unit contact vectors across a Σ7 grain boundary. -/
noncomputable def cMinus : Vec2 := (-1 / s7, s6 / s7)
noncomputable def cPlus : Vec2 := (1 / s7, s6 / s7)

lemma normSq_b1U : normSq b1U = 1 := by
  unfold normSq dot b1U
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s3_sq, s7_sq]

lemma normSq_b2U : normSq b2U = 1 := by
  unfold normSq dot b2U
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s3_sq, s7_sq]

lemma normSq_b3U : normSq b3U = 1 := by
  unfold normSq dot b3U
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s3_sq, s7_sq]

lemma normSq_b1D : normSq b1D = 1 := by
  unfold normSq dot b1D
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s3_sq, s7_sq]

lemma normSq_b2D : normSq b2D = 1 := by
  unfold normSq dot b2D
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s3_sq, s7_sq]

lemma normSq_b3D : normSq b3D = 1 := by
  unfold normSq dot b3D
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s3_sq, s7_sq]

lemma normSq_cMinus : normSq cMinus = 1 := by
  unfold normSq dot cMinus
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s6_sq, s7_sq]

lemma normSq_cPlus : normSq cPlus = 1 := by
  unfold normSq dot cPlus
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s6_sq, s7_sq]

lemma b1U_add_b2U : vadd b1U b2U = b3U := by
  unfold vadd b1U b2U b3U
  ext <;> dsimp <;> ring

lemma b1D_add_b2D : vadd b1D b2D = b3D := by
  unfold vadd b1D b2D b3D
  ext <;> dsimp <;> ring

lemma L_add_two_dx1 : L + 2 * dx1 = 4 / (2 * s7) := by
  unfold L dx1
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s7_sq]

lemma L_add_three_dx1 : L + 3 * dx1 = -1 / (2 * s7) := by
  unfold L dx1
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s7_sq]

lemma half_L_add_dx1 : L / 2 + dx1 = 1 / s7 := by
  unfold L dx1
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s7_sq]

lemma neg_half_L_sub_dx1 : -L / 2 - dx1 = -1 / s7 := by
  have h := half_L_add_dx1
  calc -L / 2 - dx1 = -(L / 2 + dx1) := by ring
    _ = -(1 / s7) := by rw [h]
    _ = -1 / s7 := by ring

/-! ### Block Structure and Vertical Coordinates -/

/-- Number of triangular layers per slab in Block A (`false`, `H = 6`) or Block B (`true`, `H = 9`). -/
def blockH (b : Bool) : ℕ := if b then 9 else 6

lemma blockH_ge_six (b : Bool) : 6 ≤ blockH b := by
  cases b <;> decide

lemma blockH_le_nine (b : Bool) : blockH b ≤ 9 := by
  cases b <;> decide

/-- Vertical span of one slab of `H` layers plus one grain boundary gap:
`(H - 1) dy₁ + s_y`. -/
noncomputable def slabSpan (H : ℕ) : ℝ := ((H - 1 : ℕ) : ℝ) * dy1 + sy

/-- Vertical height of one `(U, D)` twin-slab block of type `b`. -/
noncomputable def blockHeight (b : Bool) : ℝ := 2 * slabSpan (blockH b)

noncomputable def hA : ℝ := blockHeight false
noncomputable def hB : ℝ := blockHeight true

lemma slabSpan_formula (H : ℕ) (hH : 2 ≤ H) :
    slabSpan H = ((H - 2 : ℕ) : ℝ) * dy1 + s6 / s7 := by
  unfold slabSpan
  have h1 : ((H - 1 : ℕ) : ℝ) = ((H - 2 : ℕ) : ℝ) + 1 := by
    have : H - 1 = (H - 2) + 1 := by omega
    exact_mod_cast this
  rw [h1]
  linarith [sy_add_dy1]

lemma slabSpan_pos (H : ℕ) : 0 < slabSpan H := by
  unfold slabSpan
  have h0 : (0 : ℝ) ≤ ((H - 1 : ℕ) : ℝ) * dy1 :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt dy1_pos)
  linarith [sy_pos]

lemma hA_eq : hA = (s3 * (4 + 2 * s2)) / s7 := by
  unfold hA blockHeight blockH
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [slabSpan_formula 6 (by decide)]
  unfold dy1
  have hs7 := s7_ne_zero
  field_simp [hs7]
  norm_num
  nlinarith [s2_mul_s3]

lemma hB_eq : hB = (s3 * (7 + 2 * s2)) / s7 := by
  unfold hB blockHeight blockH
  simp only [↓reduceIte]
  rw [slabSpan_formula 9 (by decide)]
  unfold dy1
  have hs7 := s7_ne_zero
  field_simp [hs7]
  norm_num
  nlinarith [s2_mul_s3]

lemma hA_pos : 0 < hA := by
  unfold hA blockHeight blockH
  simp only [Bool.false_eq_true, ↓reduceIte]
  linarith [slabSpan_pos 6]

lemma hB_pos : 0 < hB := by
  unfold hB blockHeight blockH
  simp only [↓reduceIte]
  linarith [slabSpan_pos 9]

lemma hA_lt_hB : hA < hB := by
  rw [hA_eq, hB_eq]
  exact div_lt_div_of_pos_right (by nlinarith [s3_pos]) s7_pos

lemma hA_le_blockHeight (b : Bool) : hA ≤ blockHeight b := by
  cases b
  · exact le_rfl
  · exact le_of_lt hA_lt_hB

lemma blockHeight_le_hB (b : Bool) : blockHeight b ≤ hB := by
  cases b
  · exact le_of_lt hA_lt_hB
  · exact le_rfl

lemma blockHeight_pos (b : Bool) : 0 < blockHeight b :=
  lt_of_lt_of_le hA_pos (hA_le_blockHeight b)

/-- Area per horizontal period `L` of one slab of `H` layers plus one boundary:
`L * slabSpan H = (√3 / 2) * H + √3 (√2 - 1)`. -/
lemma area_slab (H : ℕ) (hH : 2 ≤ H) :
    L * slabSpan H = (s3 / 2) * (H : ℝ) + s3 * (s2 - 1) := by
  rw [slabSpan_formula H hH]
  unfold L dy1
  have hcast : ((H - 2 : ℕ) : ℝ) = (H : ℝ) - 2 := by
    rw [Nat.cast_sub hH]; norm_num
  rw [hcast]
  have hs7 := s7_ne_zero
  field_simp [hs7]
  nlinarith [s2_mul_s3]

/-- Vertical base coordinate `Y_n` of block `n ∈ ℤ` for slab sequence `ω : ℤ → Bool`. -/
noncomputable def blockBaseY (ω : ℤ → Bool) : ℤ → ℝ
  | Int.ofNat k => ∑ i ∈ Finset.range k, blockHeight (ω (Int.ofNat i))
  | Int.negSucc k => -(∑ i ∈ Finset.range (k + 1), blockHeight (ω (Int.negSucc i)))

@[simp] lemma blockBaseY_zero (ω : ℤ → Bool) : blockBaseY ω 0 = 0 := by
  change ∑ i ∈ Finset.range 0, blockHeight (ω (Int.ofNat i)) = 0
  simp

lemma blockBaseY_succ (ω : ℤ → Bool) (n : ℤ) :
    blockBaseY ω (n + 1) = blockBaseY ω n + blockHeight (ω n) := by
  cases n with
  | ofNat k =>
    change blockBaseY ω (Int.ofNat (k + 1)) = blockBaseY ω (Int.ofNat k) + blockHeight (ω (Int.ofNat k))
    simp only [blockBaseY, Finset.sum_range_succ]
  | negSucc k =>
    cases k with
    | zero =>
      change blockBaseY ω (Int.ofNat 0) =
        blockBaseY ω (Int.negSucc 0) + blockHeight (ω (Int.negSucc 0))
      simp [blockBaseY]
    | succ m =>
      have hsucc : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hsucc]
      simp only [blockBaseY, Finset.sum_range_succ]
      ring

lemma blockBaseY_pred (ω : ℤ → Bool) (n : ℤ) :
    blockBaseY ω (n - 1) = blockBaseY ω n - blockHeight (ω (n - 1)) := by
  have h := blockBaseY_succ ω (n - 1)
  rw [sub_add_cancel] at h
  linarith

lemma blockBaseY_strictMono (ω : ℤ → Bool) : StrictMono (blockBaseY ω) := by
  apply strictMono_int_of_lt_succ
  intro n
  rw [blockBaseY_succ]
  linarith [blockHeight_pos (ω n)]

lemma blockBaseY_mono (ω : ℤ → Bool) : Monotone (blockBaseY ω) :=
  (blockBaseY_strictMono ω).monotone

/-- Lower linear growth bound on `blockBaseY` for positive steps:
`blockBaseY ω (n + k) - blockBaseY ω n ≥ k * hA`. -/
lemma blockBaseY_add_nat_ge (ω : ℤ → Bool) (n : ℤ) (k : ℕ) :
    (k : ℝ) * hA ≤ blockBaseY ω (n + k) - blockBaseY ω n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : n + ↑(k + 1) = (n + ↑k) + 1 := by push_cast; ring
    rw [h1, blockBaseY_succ]
    have h2 : hA ≤ blockHeight (ω (n + ↑k)) := hA_le_blockHeight _
    push_cast
    linarith

lemma blockBaseY_add_nat_le (ω : ℤ → Bool) (n : ℤ) (k : ℕ) :
    blockBaseY ω (n + k) - blockBaseY ω n ≤ (k : ℝ) * hB := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : n + ↑(k + 1) = (n + ↑k) + 1 := by push_cast; ring
    rw [h1, blockBaseY_succ]
    have h2 : blockHeight (ω (n + ↑k)) ≤ hB := blockHeight_le_hB _
    push_cast
    linarith

/-- Every real height `y` lies in a unique block interval `[Y_n, Y_{n+1})`. -/
lemma exists_block_of_y (ω : ℤ → Bool) (y : ℝ) :
    ∃ n : ℤ, blockBaseY ω n ≤ y ∧ y < blockBaseY ω (n + 1) := by
  -- Find an upper bound `N : ℕ` with `y < blockBaseY ω N` and lower bound `-M` with `blockBaseY ω (-M) ≤ y`
  have hup : ∃ N : ℕ, y < blockBaseY ω (N : ℤ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (y / hA)
    refine ⟨N, ?_⟩
    have h := blockBaseY_add_nat_ge ω 0 N
    simp only [zero_add, blockBaseY_zero, sub_zero] at h
    have h1 : y < (N : ℝ) * hA := (div_lt_iff₀ hA_pos).mp hN
    linarith
  have hlo : ∃ M : ℕ, blockBaseY ω (-(M : ℤ)) ≤ y := by
    obtain ⟨M, hM⟩ := exists_nat_gt (-y / hA)
    refine ⟨M, ?_⟩
    have h := blockBaseY_add_nat_ge ω (-(M : ℤ)) M
    simp only [neg_add_cancel, blockBaseY_zero, zero_sub] at h
    have h1 : -y < (M : ℝ) * hA := (div_lt_iff₀ hA_pos).mp hM
    linarith
  rcases hup with ⟨N, hN⟩
  rcases hlo with ⟨M, hM⟩
  -- Induction on `d = N + M` over `[-(M : ℤ), (N : ℤ)]`
  have hstep : ∀ (d : ℕ) (a : ℤ),
      blockBaseY ω a ≤ y → y < blockBaseY ω (a + d) →
      ∃ n : ℤ, blockBaseY ω n ≤ y ∧ y < blockBaseY ω (n + 1) := by
    intro d
    induction d with
    | zero =>
      intro a ha1 ha2
      simp only [Nat.cast_zero, add_zero] at ha2
      linarith
    | succ d ih =>
      intro a ha1 ha2
      by_cases hmid : y < blockBaseY ω (a + 1)
      · exact ⟨a, ha1, hmid⟩
      · have hmid' : blockBaseY ω (a + 1) ≤ y := not_lt.mp hmid
        have ha2' : y < blockBaseY ω ((a + 1) + d) := by
          convert ha2 using 2; push_cast; ring
        exact ih (a + 1) hmid' ha2'
  have hNM : (-(M : ℤ)) + ↑(M + N) = (N : ℤ) := by push_cast; ring
  exact hstep (M + N) (-(M : ℤ)) hM (by rw [hNM]; exact hN)

/-! ### Explicit Indexed Sphere Centers `sitePos` and Point Set `Sigma7Packing ω` -/

/-- Index of a sphere center in `Sigma7Packing ω`. -/
structure Site (ω : ℤ → Bool) where
  blk : ℤ
  isD : Bool
  layer : ℕ
  hlayer : layer < blockH (ω blk)
  horz : ℤ
  deriving DecidableEq

/-- Vertical base coordinate of the slab `(blk, isD)`. -/
noncomputable def slabBaseY (ω : ℤ → Bool) (blk : ℤ) (isD : Bool) : ℝ :=
  if isD then blockBaseY ω blk + slabSpan (blockH (ω blk)) else blockBaseY ω blk

/-- Euclidean coordinates of sphere center `i : Site ω` in `ℝ²`. -/
noncomputable def sitePos (ω : ℤ → Bool) (i : Site ω) : Vec2 :=
  if i.isD then
    ((i.horz : ℝ) * L + ((blockH (ω i.blk) - 1 : ℕ) : ℝ) * dx1 + L / 2 - (i.layer : ℝ) * dx1,
     blockBaseY ω i.blk + slabSpan (blockH (ω i.blk)) + (i.layer : ℝ) * dy1)
  else
    ((i.horz : ℝ) * L + (i.layer : ℝ) * dx1,
     blockBaseY ω i.blk + (i.layer : ℝ) * dy1)

/-- The infinite sphere-packing point configuration `X(ω) ⊆ ℝ²`. -/
noncomputable def Sigma7Packing (ω : ℤ → Bool) : Set Vec2 :=
  Set.range (sitePos ω)

/-! ### Exact Displacement Formulas Along All Bulk and Boundary Contacts -/

/-- `U`-slab internal step `b1U`: `(blk, false, k, m) → (blk, false, k+1, m)`. -/
lemma sitePos_U_b1 (ω : ℤ → Bool) (n : ℤ) (k : ℕ) (hk : k + 1 < blockH (ω n)) (m : ℤ) :
    vsub (sitePos ω ⟨n, false, k + 1, hk, m⟩)
         (sitePos ω ⟨n, false, k, by omega, m⟩) = b1U := by
  unfold vsub sitePos b1U dx1 dy1
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  ext <;> dsimp <;> ring

/-- `U`-slab internal step `b2U`: `(blk, false, k, m) → (blk, false, k+2, m+1)`. -/
lemma sitePos_U_b2 (ω : ℤ → Bool) (n : ℤ) (k : ℕ) (hk : k + 2 < blockH (ω n)) (m : ℤ) :
    vsub (sitePos ω ⟨n, false, k + 2, hk, m + 1⟩)
         (sitePos ω ⟨n, false, k, by omega, m⟩) = b2U := by
  unfold vsub sitePos b2U
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Int.cast_add, Int.cast_one]
  ext
  · dsimp
    linarith [L_add_two_dx1]
  · dsimp; unfold dy1; ring

/-- `U`-slab internal step `b3U`: `(blk, false, k, m) → (blk, false, k+3, m+1)`. -/
lemma sitePos_U_b3 (ω : ℤ → Bool) (n : ℤ) (k : ℕ) (hk : k + 3 < blockH (ω n)) (m : ℤ) :
    vsub (sitePos ω ⟨n, false, k + 3, hk, m + 1⟩)
         (sitePos ω ⟨n, false, k, by omega, m⟩) = b3U := by
  unfold vsub sitePos b3U
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Int.cast_add, Int.cast_one]
  ext
  · dsimp
    linarith [L_add_three_dx1]
  · dsimp; unfold dy1; ring

/-- `D`-slab internal step `b1D`: `(blk, true, j, m) → (blk, true, j+1, m)`. -/
lemma sitePos_D_b1 (ω : ℤ → Bool) (n : ℤ) (j : ℕ) (hj : j + 1 < blockH (ω n)) (m : ℤ) :
    vsub (sitePos ω ⟨n, true, j + 1, hj, m⟩)
         (sitePos ω ⟨n, true, j, by omega, m⟩) = b1D := by
  unfold vsub sitePos b1D dx1 dy1
  simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
  ext <;> dsimp <;> ring

/-- `D`-slab internal step `b2D`: `(blk, true, j, m) → (blk, true, j+2, m-1)`. -/
lemma sitePos_D_b2 (ω : ℤ → Bool) (n : ℤ) (j : ℕ) (hj : j + 2 < blockH (ω n)) (m : ℤ) :
    vsub (sitePos ω ⟨n, true, j + 2, hj, m - 1⟩)
         (sitePos ω ⟨n, true, j, by omega, m⟩) = b2D := by
  unfold vsub sitePos b2D
  simp only [↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Int.cast_sub, Int.cast_one]
  ext
  · dsimp
    have h1 : ((m : ℝ) - 1) * L + ↑(blockH (ω n) - 1) * dx1 + L / 2 - (↑j + 2) * dx1 -
        ((m : ℝ) * L + ↑(blockH (ω n) - 1) * dx1 + L / 2 - ↑j * dx1) = -(L + 2 * dx1) := by ring
    rw [h1, L_add_two_dx1]; ring
  · dsimp; unfold dy1; ring

/-- `D`-slab internal step `b3D`: `(blk, true, j, m) → (blk, true, j+3, m-1)`. -/
lemma sitePos_D_b3 (ω : ℤ → Bool) (n : ℤ) (j : ℕ) (hj : j + 3 < blockH (ω n)) (m : ℤ) :
    vsub (sitePos ω ⟨n, true, j + 3, hj, m - 1⟩)
         (sitePos ω ⟨n, true, j, by omega, m⟩) = b3D := by
  unfold vsub sitePos b3D
  simp only [↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Int.cast_sub, Int.cast_one]
  ext
  · dsimp
    have h1 : ((m : ℝ) - 1) * L + ↑(blockH (ω n) - 1) * dx1 + L / 2 - (↑j + 3) * dx1 -
        ((m : ℝ) * L + ↑(blockH (ω n) - 1) * dx1 + L / 2 - ↑j * dx1) = -(L + 3 * dx1) := by ring
    rw [h1, L_add_three_dx1]; ring
  · dsimp; unfold dy1; ring

/-- Boundary contact `cPlus` inside block `n`: `U(H-2, m) → D(0, m)`. -/
lemma sitePos_UD_cPlus (ω : ℤ → Bool) (n : ℤ) (m : ℤ) :
    vsub (sitePos ω ⟨n, true, 0, by have := blockH_ge_six (ω n); omega, m⟩)
         (sitePos ω ⟨n, false, blockH (ω n) - 2, by have := blockH_ge_six (ω n); omega, m⟩) = cPlus := by
  have hH : 6 ≤ blockH (ω n) := blockH_ge_six (ω n)
  have hcast : ((blockH (ω n) - 1 : ℕ) : ℝ) - ((blockH (ω n) - 2 : ℕ) : ℝ) = 1 := by
    have : blockH (ω n) - 1 = (blockH (ω n) - 2) + 1 := by omega
    rw [this]; push_cast; ring
  unfold vsub sitePos slabSpan cPlus
  simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_zero, zero_mul, sub_zero, add_zero]
  ext
  · dsimp
    have : (m : ℝ) * L + ↑(blockH (ω n) - 1) * dx1 + L / 2 - ((m : ℝ) * L + ↑(blockH (ω n) - 2) * dx1) =
        L / 2 + (↑(blockH (ω n) - 1) - ↑(blockH (ω n) - 2)) * dx1 := by ring
    rw [this, hcast, one_mul, half_L_add_dx1]
  · dsimp
    have : blockBaseY ω n + (↑(blockH (ω n) - 1) * dy1 + sy) - (blockBaseY ω n + ↑(blockH (ω n) - 2) * dy1) =
        sy + (↑(blockH (ω n) - 1) - ↑(blockH (ω n) - 2)) * dy1 := by ring
    rw [this, hcast, one_mul, sy_add_dy1]

/-- Boundary contact `cMinus` inside block `n`: `U(H-1, m) → D(1, m-1)`. -/
lemma sitePos_UD_cMinus (ω : ℤ → Bool) (n : ℤ) (m : ℤ) :
    vsub (sitePos ω ⟨n, true, 1, by have := blockH_ge_six (ω n); omega, m - 1⟩)
         (sitePos ω ⟨n, false, blockH (ω n) - 1, by have := blockH_ge_six (ω n); omega, m⟩) = cMinus := by
  unfold vsub sitePos slabSpan cMinus
  simp only [↓reduceIte, Bool.false_eq_true, Int.cast_sub, Int.cast_one, Nat.cast_one, one_mul]
  ext
  · dsimp
    have : ((m : ℝ) - 1) * L + ↑(blockH (ω n) - 1) * dx1 + L / 2 - dx1 -
        ((m : ℝ) * L + ↑(blockH (ω n) - 1) * dx1) = -L / 2 - dx1 := by ring
    rw [this, neg_half_L_sub_dx1]
  · dsimp
    linarith [sy_add_dy1]

/-- Boundary contact `cMinus` between blocks `n` and `n+1`: `D(n, H-2, m) → U(n+1, 0, m)`. -/
lemma sitePos_DU_cMinus (ω : ℤ → Bool) (n : ℤ) (m : ℤ) :
    vsub (sitePos ω ⟨n + 1, false, 0, by have := blockH_ge_six (ω (n + 1)); omega, m⟩)
         (sitePos ω ⟨n, true, blockH (ω n) - 2, by have := blockH_ge_six (ω n); omega, m⟩) = cMinus := by
  have hH : 6 ≤ blockH (ω n) := blockH_ge_six (ω n)
  have hcast : ((blockH (ω n) - 1 : ℕ) : ℝ) - ((blockH (ω n) - 2 : ℕ) : ℝ) = 1 := by
    have : blockH (ω n) - 1 = (blockH (ω n) - 2) + 1 := by omega
    rw [this]; push_cast; ring
  unfold vsub sitePos cMinus
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
  rw [blockBaseY_succ]
  unfold blockHeight slabSpan
  ext
  · dsimp
    have : (m : ℝ) * L - ((m : ℝ) * L + ↑(blockH (ω n) - 1) * dx1 + L / 2 - ↑(blockH (ω n) - 2) * dx1) =
        -L / 2 - (↑(blockH (ω n) - 1) - ↑(blockH (ω n) - 2)) * dx1 := by ring
    rw [this, hcast, one_mul, neg_half_L_sub_dx1]
  · dsimp
    have : blockBaseY ω n + 2 * (↑(blockH (ω n) - 1) * dy1 + sy) -
        (blockBaseY ω n + (↑(blockH (ω n) - 1) * dy1 + sy) + ↑(blockH (ω n) - 2) * dy1) =
        sy + (↑(blockH (ω n) - 1) - ↑(blockH (ω n) - 2)) * dy1 := by ring
    rw [this, hcast, one_mul, sy_add_dy1]

/-- Boundary contact `cPlus` between blocks `n` and `n+1`: `D(n, H-1, m) → U(n+1, 1, m+1)`. -/
lemma sitePos_DU_cPlus (ω : ℤ → Bool) (n : ℤ) (m : ℤ) :
    vsub (sitePos ω ⟨n + 1, false, 1, by have := blockH_ge_six (ω (n + 1)); omega, m + 1⟩)
         (sitePos ω ⟨n, true, blockH (ω n) - 1, by have := blockH_ge_six (ω n); omega, m⟩) = cPlus := by
  unfold vsub sitePos cPlus
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_one, Nat.cast_one, one_mul]
  rw [blockBaseY_succ]
  unfold blockHeight slabSpan
  ext
  · dsimp
    have : ((m : ℝ) + 1) * L + dx1 -
        ((m : ℝ) * L + ↑(blockH (ω n) - 1) * dx1 + L / 2 - ↑(blockH (ω n) - 1) * dx1) =
        L / 2 + dx1 := by ring
    rw [this, half_L_add_dx1]
  · dsimp
    linarith [sy_add_dy1]

/-- Horizontal period shift of any site: advancing `horz` by `1` shifts position by `(L, 0)`. -/
lemma sitePos_horz_add (ω : ℤ → Bool) (i : Site ω) (d : ℤ) :
    sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, i.horz + d⟩ =
    vadd (sitePos ω i) ((d : ℝ) * L, 0) := by
  unfold sitePos vadd
  cases i.isD <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add] <;> ext <;> dsimp <;> ring

end TorquatoStillinger
