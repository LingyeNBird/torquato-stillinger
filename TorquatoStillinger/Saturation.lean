module

public import TorquatoStillinger.Packing
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section


/-!
# Uniform Saturation of `Sigma7Packing ω`

We prove that for **every** binary slab sequence `ω : ℤ → Bool`, every point `x ∈ ℝ²` lies within
squared Euclidean distance `3/4 < 1` of some sphere center in `Sigma7Packing ω` (the true exact
Voronoi covering radius squared is `≈ 0.5736`). Hence no unit-diameter disk can be inserted
anywhere in `ℝ²` without overlapping the packing (`IsUniformlySaturated`, hence `IsSaturated`).
-/

namespace TorquatoStillinger

/-! ### Sharp Rational Bounds on Fundamental Constants -/

private lemma dx1_bounds : (-95 : ℝ) / 100 < dx1 ∧ dx1 < -94 / 100 := by
  unfold dx1
  have ⟨h1, h2⟩ := s7_bounds
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

private lemma dy1_bounds : (326 : ℝ) / 1000 < dy1 ∧ dy1 < 330 / 1000 := by
  unfold dy1
  have ⟨hs3l, hs3u⟩ := s3_bounds
  have ⟨hs7l, hs7u⟩ := s7_bounds
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

private lemma sy_bounds : (590 : ℝ) / 1000 < sy ∧ sy < 605 / 1000 := by
  unfold sy
  have ⟨hs6l, hs6u⟩ := s6_bounds
  have ⟨hs7l, hs7u⟩ := s7_bounds
  have ⟨hdy1l, hdy1u⟩ := dy1_bounds
  have hq1 : (920 : ℝ) / 1000 < s6 / s7 := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hq2 : s6 / s7 < (930 : ℝ) / 1000 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  constructor <;> linarith

/-! ### Modular Reduction Modulo `L = √7` -/

/-- For any `x : ℝ`, there is an integer `m : ℤ` with `0 ≤ x - m * L` and `x - m * L ≤ L`. -/
private lemma exists_mod_L (x : ℝ) : ∃ m : ℤ, 0 ≤ x - (m : ℝ) * L ∧ x - (m : ℝ) * L ≤ L := by
  refine ⟨⌊x / L⌋, ?_, ?_⟩
  · have h : (⌊x / L⌋ : ℝ) ≤ x / L := Int.floor_le (x / L)
    have h1 : (⌊x / L⌋ : ℝ) * L ≤ x := (le_div_iff₀ L_pos).mp h
    linarith
  · have h : x / L < (⌊x / L⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / L)
    have h1 : x < ((⌊x / L⌋ : ℝ) + 1) * L := (div_lt_iff₀ L_pos).mp h
    linarith

/-! ### Canonical 4-Point Slab-Strip Cover -/

/-- Any point `(u, v) ∈ [0, L] × [0, dy1]` has squared distance `≤ 3/4` to one of the 4 canonical
slab sites `(0, 0)`, `(L + 2*dx1, 2*dy1)`, `(L + dx1, dy1)`, or `(L, 0)`. -/
private lemma canonical_slab_strip_cover (u v : ℝ)
    (hu0 : 0 ≤ u) (huL : u ≤ L) (hv0 : 0 ≤ v) (hv1 : v ≤ dy1) :
    distSq (u, v) (0, 0) ≤ 3 / 4 ∨
    distSq (u, v) (L + 2 * dx1, 2 * dy1) ≤ 3 / 4 ∨
    distSq (u, v) (L + dx1, dy1) ≤ 3 / 4 ∨
    distSq (u, v) (L, 0) ≤ 3 / 4 := by
  have hLlo : (264 : ℝ) / 100 < L := s7_bounds.1
  have hLhi : L < (265 : ℝ) / 100 := s7_bounds.2
  have ⟨hdx1l, hdx1u⟩ := dx1_bounds
  have ⟨hdy1l, hdy1u⟩ := dy1_bounds
  by_cases h1 : u ≤ 38 / 100
  · left
    unfold distSq normSq dot vsub; dsimp only
    nlinarith
  · by_cases h2 : u ≤ 123 / 100
    · right; left
      unfold distSq normSq dot vsub; dsimp only
      nlinarith
    · by_cases h3 : u ≤ 218 / 100
      · right; right; left
        unfold distSq normSq dot vsub; dsimp only
        nlinarith
      · right; right; right
        unfold distSq normSq dot vsub; dsimp only
        nlinarith

/-! ### Canonical 5-Point Grain-Boundary Cover -/

/-- Any point `(u, v) ∈ [0, L] × [0, sy]` has squared distance `≤ 3/4` to one of the 5 canonical
boundary sites:
* `D(0, 0) = (0, 0)`
* `D(0, 1) = (L, 0)`
* `D(1, 1) = (L + dx1, -dy1)`
* `U(0, 0) = (L / 2, sy)`
* `U(1, 0) = (L / 2 + dx1, sy + dy1)` -/
private lemma canonical_boundary_cover (u v : ℝ)
    (hu0 : 0 ≤ u) (huL : u ≤ L) (hv0 : 0 ≤ v) (hv1 : v ≤ sy) :
    distSq (u, v) (0, 0) ≤ 3 / 4 ∨
    distSq (u, v) (L, 0) ≤ 3 / 4 ∨
    distSq (u, v) (L + dx1, -dy1) ≤ 3 / 4 ∨
    distSq (u, v) (L / 2, sy) ≤ 3 / 4 ∨
    distSq (u, v) (L / 2 + dx1, sy + dy1) ≤ 3 / 4 := by
  have hLlo : (264 : ℝ) / 100 < L := s7_bounds.1
  have hLhi : L < (265 : ℝ) / 100 := s7_bounds.2
  have ⟨hdx1l, hdx1u⟩ := dx1_bounds
  have ⟨hdy1l, hdy1u⟩ := dy1_bounds
  have ⟨hsyl, hsyu⟩ := sy_bounds
  by_cases hv : v ≤ sy / 2
  · -- Lower half `[0, sy/2]`
    by_cases h1 : u ≤ 80 / 100
    · left
      unfold distSq normSq dot vsub; dsimp only
      nlinarith
    · by_cases h2 : u ≤ 150 / 100
      · right; right; right; left
        unfold distSq normSq dot vsub; dsimp only
        nlinarith
      · by_cases h3 : u ≤ 200 / 100
        · right; right; left
          unfold distSq normSq dot vsub; dsimp only
          nlinarith
        · right; left
          unfold distSq normSq dot vsub; dsimp only
          nlinarith
  · -- Upper half `[sy/2, sy]`
    by_cases h1 : u ≤ 30 / 100
    · left
      unfold distSq normSq dot vsub; dsimp only
      nlinarith
    · by_cases h2 : u ≤ 85 / 100
      · right; right; right; right
        unfold distSq normSq dot vsub; dsimp only
        nlinarith
      · by_cases h3 : u ≤ 205 / 100
        · right; right; right; left
          unfold distSq normSq dot vsub; dsimp only
          nlinarith
        · right; left
          unfold distSq normSq dot vsub; dsimp only
          nlinarith

/-! ### Covering Each of the 4 Vertical Regions of a Block `n` -/

/-- Find integer layer `k < H - 1` such that `k * dy1 ≤ y ≤ (k + 1) * dy1`. -/
private lemma exists_layer_interval (H : ℕ) (hH : 2 ≤ H) (y : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ ((H - 1 : ℕ) : ℝ) * dy1) :
    ∃ k : ℕ, k + 1 < H ∧ (k : ℝ) * dy1 ≤ y ∧ y ≤ ((k + 1 : ℕ) : ℝ) * dy1 := by
  have hstep : ∀ (N : ℕ), 0 ≤ y → y ≤ (N : ℝ) * dy1 → 1 ≤ N →
      ∃ k : ℕ, k < N ∧ (k : ℝ) * dy1 ≤ y ∧ y ≤ ((k + 1 : ℕ) : ℝ) * dy1 := by
    intro N
    induction N with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro h0 h1 _
      by_cases hm : m = 0
      · subst hm
        exact ⟨0, by omega, by simpa using h0, by simpa using h1⟩
      · by_cases hlt : y ≤ (m : ℝ) * dy1
        · rcases ih h0 hlt (by omega) with ⟨k, hk, hka, hkb⟩
          exact ⟨k, by omega, hka, hkb⟩
        · refine ⟨m, by omega, le_of_not_ge hlt, h1⟩
  rcases hstep (H - 1) hy0 hy1 (by omega) with ⟨k, hk, hka, hkb⟩
  exact ⟨k, by omega, hka, hkb⟩

/-- Cover any point inside a `U`-slab (`blockBaseY ω n ≤ x.2 ≤ blockBaseY ω n + (H-1)*dy1`). -/
private lemma cover_U_slab (ω : ℤ → Bool) (n : ℤ) (x : Vec2)
    (hy0 : blockBaseY ω n ≤ x.2)
    (hy1 : x.2 ≤ blockBaseY ω n + ((blockH (ω n) - 1 : ℕ) : ℝ) * dy1) :
    ∃ i : Site ω, distSq x (sitePos ω i) ≤ 3 / 4 := by
  set H := blockH (ω n)
  have hH6 : 6 ≤ H := blockH_ge_six (ω n)
  rcases exists_layer_interval H (by omega) (x.2 - blockBaseY ω n) (by linarith) (by linarith) with
    ⟨k, hk, hka, hkb⟩
  by_cases hk2 : k + 2 < H
  · -- Upward orientation: layers k, k+1, k+2
    rcases exists_mod_L (x.1 - (k : ℝ) * dx1) with ⟨m, hm0, hmL⟩
    set u := x.1 - (k : ℝ) * dx1 - (m : ℝ) * L
    set v := x.2 - blockBaseY ω n - (k : ℝ) * dy1
    have hcov := canonical_slab_strip_cover u v hm0 hmL (by linarith) (by
      have : ((k + 1 : ℕ) : ℝ) * dy1 = (k : ℝ) * dy1 + dy1 := by push_cast; ring
      linarith)
    rcases hcov with hc | hc | hc | hc
    · refine ⟨⟨n, false, k, by omega, m⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [Bool.false_eq_true, ↓reduceIte, u, v]; ring
    · refine ⟨⟨n, false, k + 2, hk2, m + 1⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Int.cast_add, Int.cast_one, u, v]; ring
    · refine ⟨⟨n, false, k + 1, by omega, m + 1⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one, u, v]; ring
    · refine ⟨⟨n, false, k, by omega, m + 1⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_one, u, v]; ring
  · -- Top strip (`k = H - 2`): upside-down reflection uses layers H-1, H-2, H-3
    have hk_eq : k = H - 2 := by omega
    set ktop := H - 1
    -- Reflect: u' = ((ktop : ℝ)*dx1 - x.1) mod L, v' = blockBaseY ω n + ktop*dy1 - x.2 ∈ [0, dy1]
    rcases exists_mod_L ((ktop : ℝ) * dx1 - x.1) with ⟨m, hm0, hmL⟩
    set u := (ktop : ℝ) * dx1 - x.1 - (m : ℝ) * L
    set v := blockBaseY ω n + (ktop : ℝ) * dy1 - x.2
    have hv0 : 0 ≤ v := by dsimp [v, ktop]; linarith
    have hv1 : v ≤ dy1 := by
      have : (ktop : ℝ) = (k : ℝ) + 1 := by
        have : ktop = k + 1 := by omega
        exact_mod_cast this
      dsimp [v]; rw [this]; linarith
    have hcov := canonical_slab_strip_cover u v hm0 hmL hv0 hv1
    rcases hcov with hc | hc | hc | hc
    · refine ⟨⟨n, false, ktop, by omega, -m⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, u, v]; ring
    · refine ⟨⟨n, false, ktop - 2, by omega, -(m + 1)⟩, ?_⟩
      have hcast : ((ktop - 2 : ℕ) : ℝ) = (ktop : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_one, hcast, u, v]; ring
    · refine ⟨⟨n, false, ktop - 1, by omega, -(m + 1)⟩, ?_⟩
      have hcast : ((ktop - 1 : ℕ) : ℝ) = (ktop : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_one, hcast, u, v]; ring
    · refine ⟨⟨n, false, ktop, by omega, -(m + 1)⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_one, u, v]; ring

/-- Cover any point inside a `D`-slab. -/
private lemma cover_D_slab (ω : ℤ → Bool) (n : ℤ) (x : Vec2)
    (hy0 : blockBaseY ω n + slabSpan (blockH (ω n)) ≤ x.2)
    (hy1 : x.2 ≤ blockBaseY ω n + slabSpan (blockH (ω n)) + ((blockH (ω n) - 1 : ℕ) : ℝ) * dy1) :
    ∃ i : Site ω, distSq x (sitePos ω i) ≤ 3 / 4 := by
  set H := blockH (ω n)
  have hH6 : 6 ≤ H := blockH_ge_six (ω n)
  set y0 := blockBaseY ω n + slabSpan H
  set x0 := ((H - 1 : ℕ) : ℝ) * dx1 + L / 2
  rcases exists_layer_interval H (by omega) (x.2 - y0) (by linarith) (by linarith) with
    ⟨j, hj, hja, hjb⟩
  by_cases hj2 : j + 2 < H
  · -- Horizontal reflection of U: x_D(j, m) = x0 + m*L - j*dx1, so (x0 - x.1) - j*dx1 has step +dx1!
    rcases exists_mod_L (x0 - x.1 - (j : ℝ) * dx1) with ⟨m, hm0, hmL⟩
    set u := x0 - x.1 - (j : ℝ) * dx1 - (m : ℝ) * L
    set v := x.2 - y0 - (j : ℝ) * dy1
    have hcov := canonical_slab_strip_cover u v hm0 hmL (by linarith) (by
      have : ((j + 1 : ℕ) : ℝ) * dy1 = (j : ℝ) * dy1 + dy1 := by push_cast; ring
      linarith)
    rcases hcov with hc | hc | hc | hc
    · refine ⟨⟨n, true, j, by omega, -m⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [↓reduceIte, Int.cast_neg, u, v, x0, y0, H]; ring
    · refine ⟨⟨n, true, j + 2, hj2, -(m + 1)⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Int.cast_neg, Int.cast_add, Int.cast_one, u, v, x0, y0, H]; ring
    · refine ⟨⟨n, true, j + 1, by omega, -(m + 1)⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, Int.cast_neg, Int.cast_add, Int.cast_one, u, v, x0, y0, H]; ring
    · refine ⟨⟨n, true, j, by omega, -(m + 1)⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_one, u, v, x0, y0, H]; ring
  · -- Top strip (`j = H - 2`): upside-down + horizontal reflection uses jtop, jtop-1, jtop-2
    have hj_eq : j = H - 2 := by omega
    set jtop := H - 1
    rcases exists_mod_L (x.1 - x0 + (jtop : ℝ) * dx1) with ⟨m, hm0, hmL⟩
    set u := x.1 - x0 + (jtop : ℝ) * dx1 - (m : ℝ) * L
    set v := y0 + (jtop : ℝ) * dy1 - x.2
    have hv0 : 0 ≤ v := by dsimp [v, jtop, y0, H]; linarith
    have hv1 : v ≤ dy1 := by
      have : (jtop : ℝ) = (j : ℝ) + 1 := by
        have : jtop = j + 1 := by omega
        exact_mod_cast this
      dsimp [v]; rw [this]; linarith
    have hcov := canonical_slab_strip_cover u v hm0 hmL hv0 hv1
    rcases hcov with hc | hc | hc | hc
    · refine ⟨⟨n, true, jtop, by omega, m⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [↓reduceIte, u, v, x0, y0, H]; ring
    · refine ⟨⟨n, true, jtop - 2, by omega, m + 1⟩, ?_⟩
      have hcast : ((jtop - 2 : ℕ) : ℝ) = (jtop : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [↓reduceIte, Int.cast_add, Int.cast_one, hcast, u, v, x0, y0, H]; ring
    · refine ⟨⟨n, true, jtop - 1, by omega, m + 1⟩, ?_⟩
      have hcast : ((jtop - 1 : ℕ) : ℝ) = (jtop : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [↓reduceIte, Int.cast_add, Int.cast_one, hcast, u, v, x0, y0, H]; ring
    · refine ⟨⟨n, true, jtop, by omega, m + 1⟩, ?_⟩
      convert hc using 1; unfold distSq normSq dot vsub sitePos
      simp only [↓reduceIte, Int.cast_add, Int.cast_one, u, v, x0, y0, H]; ring

/-- Cover any point inside the `U(n) → D(n)` grain-boundary gap. -/
private lemma cover_UD_gap (ω : ℤ → Bool) (n : ℤ) (x : Vec2)
    (hy0 : blockBaseY ω n + ((blockH (ω n) - 1 : ℕ) : ℝ) * dy1 ≤ x.2)
    (hy1 : x.2 ≤ blockBaseY ω n + slabSpan (blockH (ω n))) :
    ∃ i : Site ω, distSq x (sitePos ω i) ≤ 3 / 4 := by
  set H := blockH (ω n)
  have hH6 : 6 ≤ H := blockH_ge_six (ω n)
  set x0 := ((H - 1 : ℕ) : ℝ) * dx1
  set ytop := blockBaseY ω n + ((H - 1 : ℕ) : ℝ) * dy1
  -- Horizontal reflection `u = (x0 - x.1) - m * L ∈ [0, L]`, `v = x.2 - ytop ∈ [0, sy]`
  rcases exists_mod_L (x0 - x.1) with ⟨m, hm0, hmL⟩
  set u := x0 - x.1 - (m : ℝ) * L
  set v := x.2 - ytop
  have hv0 : 0 ≤ v := by dsimp [v, ytop, H]; linarith
  have hv1 : v ≤ sy := by dsimp [v, ytop, H]; unfold slabSpan at hy1; linarith
  have hcov := canonical_boundary_cover u v hm0 hmL hv0 hv1
  have hcast1 : ((H - 2 : ℕ) : ℝ) = ((H - 1 : ℕ) : ℝ) - 1 := by
    have : H - 1 = (H - 2) + 1 := by omega
    rw [this]; push_cast; ring
  rcases hcov with hc | hc | hc | hc | hc
  · -- D(0,0) corresponds to U(H-1, -m)
    refine ⟨⟨n, false, H - 1, by omega, -m⟩, ?_⟩
    convert hc using 1; unfold distSq normSq dot vsub sitePos
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, u, v, x0, ytop, H]; ring
  · -- D(0,1) corresponds to U(H-1, -(m+1))
    refine ⟨⟨n, false, H - 1, by omega, -(m + 1)⟩, ?_⟩
    convert hc using 1; unfold distSq normSq dot vsub sitePos
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_one, u, v, x0, ytop, H]; ring
  · -- D(1,1) corresponds to U(H-2, -(m+1))
    refine ⟨⟨n, false, H - 2, by omega, -(m + 1)⟩, ?_⟩
    convert hc using 1; unfold distSq normSq dot vsub sitePos
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_one, hcast1, u, v, x0, ytop, H]; ring
  · -- U(0,0) corresponds to D(0, -(m+1)) since x_D(0, -(m+1)) = x0 - (m+1)*L + L/2 = x0 - m*L - L/2
    refine ⟨⟨n, true, 0, by omega, -(m + 1)⟩, ?_⟩
    convert hc using 1; unfold distSq normSq dot vsub sitePos slabSpan
    simp only [↓reduceIte, Nat.cast_zero, zero_mul, sub_zero, add_zero, Int.cast_neg, Int.cast_add, Int.cast_one, u, v, x0, ytop, H]; ring
  · -- U(1,0) corresponds to D(1, -(m+1))
    refine ⟨⟨n, true, 1, by omega, -(m + 1)⟩, ?_⟩
    convert hc using 1; unfold distSq normSq dot vsub sitePos slabSpan
    simp only [↓reduceIte, Nat.cast_one, one_mul, Int.cast_neg, Int.cast_add, Int.cast_one, u, v, x0, ytop, H]; ring

/-- Cover any point inside the `D(n) → U(n+1)` grain-boundary gap. -/
private lemma cover_DU_gap (ω : ℤ → Bool) (n : ℤ) (x : Vec2)
    (hy0 : blockBaseY ω n + slabSpan (blockH (ω n)) + ((blockH (ω n) - 1 : ℕ) : ℝ) * dy1 ≤ x.2)
    (hy1 : x.2 ≤ blockBaseY ω (n + 1)) :
    ∃ i : Site ω, distSq x (sitePos ω i) ≤ 3 / 4 := by
  set H := blockH (ω n)
  have hH6 : 6 ≤ H := blockH_ge_six (ω n)
  have hHn1 : 6 ≤ blockH (ω (n + 1)) := blockH_ge_six (ω (n + 1))
  set ytop := blockBaseY ω n + slabSpan H + ((H - 1 : ℕ) : ℝ) * dy1
  -- Shift `u = (x.1 - L / 2) - m * L ∈ [0, L]`, `v = x.2 - ytop ∈ [0, sy]`
  rcases exists_mod_L (x.1 - L / 2) with ⟨m, hm0, hmL⟩
  set u := x.1 - L / 2 - (m : ℝ) * L
  set v := x.2 - ytop
  have hv0 : 0 ≤ v := by dsimp [v, ytop, H]; linarith
  have hv1 : v ≤ sy := by
    dsimp [v, ytop, H]
    rw [blockBaseY_succ] at hy1
    unfold blockHeight at hy1
    unfold slabSpan at hy1 ⊢
    linarith
  have hcov := canonical_boundary_cover u v hm0 hmL hv0 hv1
  have hcast1 : ((H - 2 : ℕ) : ℝ) = ((H - 1 : ℕ) : ℝ) - 1 := by
    have : H - 1 = (H - 2) + 1 := by omega
    rw [this]; push_cast; ring
  rcases hcov with hc | hc | hc | hc | hc
  · -- D(0,0) = D(n, H-1, m)
    refine ⟨⟨n, true, H - 1, by omega, m⟩, ?_⟩
    convert hc using 1; unfold distSq normSq dot vsub sitePos
    simp only [↓reduceIte, u, v, ytop, H]; ring
  · -- D(0,1) = D(n, H-1, m+1)
    refine ⟨⟨n, true, H - 1, by omega, m + 1⟩, ?_⟩
    convert hc using 1; unfold distSq normSq dot vsub sitePos
    simp only [↓reduceIte, Int.cast_add, Int.cast_one, u, v, ytop, H]; ring
  · -- D(1,1) = D(n, H-2, m+1)
    refine ⟨⟨n, true, H - 2, by omega, m + 1⟩, ?_⟩
    convert hc using 1; unfold distSq normSq dot vsub sitePos
    simp only [↓reduceIte, Int.cast_add, Int.cast_one, hcast1, u, v, ytop, H]; ring
  · -- U(0,0) = U(n+1, 0, m+1)
    refine ⟨⟨n + 1, false, 0, by omega, m + 1⟩, ?_⟩
    convert hc using 1; unfold distSq normSq dot vsub sitePos
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, Int.cast_add, Int.cast_one, u, v, ytop, H]
    rw [blockBaseY_succ]; unfold blockHeight slabSpan; ring
  · -- U(1,0) = U(n+1, 1, m+1)
    refine ⟨⟨n + 1, false, 1, by omega, m + 1⟩, ?_⟩
    convert hc using 1; unfold distSq normSq dot vsub sitePos
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one, one_mul, Int.cast_add, Int.cast_one, u, v, ytop, H]
    rw [blockBaseY_succ]; unfold blockHeight slabSpan; ring

/-! ### Main Uniform Saturation Theorem -/

/-- For every `ω : ℤ → Bool`, `Sigma7Packing ω` is uniformly saturated with covering radius
squared `≤ 3/4 < 1`. -/
theorem sigma7_isUniformlySaturated (ω : ℤ → Bool) :
    IsUniformlySaturated (Sigma7Packing ω) := by
  refine ⟨3 / 4, by norm_num, fun x => ?_⟩
  rcases exists_block_of_y ω x.2 with ⟨n, hn0, hn1⟩
  set H := blockH (ω n)
  by_cases h1 : x.2 ≤ blockBaseY ω n + ((H - 1 : ℕ) : ℝ) * dy1
  · rcases cover_U_slab ω n x hn0 h1 with ⟨i, hi⟩
    exact ⟨sitePos ω i, ⟨i, rfl⟩, hi⟩
  · by_cases h2 : x.2 ≤ blockBaseY ω n + slabSpan H
    · rcases cover_UD_gap ω n x (le_of_not_ge h1) h2 with ⟨i, hi⟩
      exact ⟨sitePos ω i, ⟨i, rfl⟩, hi⟩
    · by_cases h3 : x.2 ≤ blockBaseY ω n + slabSpan H + ((H - 1 : ℕ) : ℝ) * dy1
      · rcases cover_D_slab ω n x (le_of_not_ge h2) h3 with ⟨i, hi⟩
        exact ⟨sitePos ω i, ⟨i, rfl⟩, hi⟩
      · rcases cover_DU_gap ω n x (le_of_not_ge h3) (le_of_lt hn1) with ⟨i, hi⟩
        exact ⟨sitePos ω i, ⟨i, rfl⟩, hi⟩

theorem sigma7_isSaturated (ω : ℤ → Bool) : IsSaturated (Sigma7Packing ω) :=
  (sigma7_isUniformlySaturated ω).isSaturated

end TorquatoStillinger
