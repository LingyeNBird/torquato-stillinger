module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section


/-!
# Core Definitions for the Original Torquato–Stillinger Conjecture in ℝ²

This module formalizes the geometric and mechanical definitions appearing in the original
Torquato–Stillinger (2003) conjecture:
> "Any strictly jammed, saturated infinite packing of identical spheres is hyperuniform."

We work with unit-diameter spheres (radius 1/2), so the non-overlap condition on centers
`X ⊆ ℝ²` is `‖p - q‖ ≥ 1` for all `p ≠ q` in `X`. We provide an explicit isometric
equivalence between `Vec2 := ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`.
-/

namespace TorquatoStillinger

/-- Two-dimensional Euclidean vectors represented as pairs `(x, y) ∈ ℝ × ℝ`. -/
abbrev Vec2 := ℝ × ℝ

/-- Vector addition on `Vec2`. -/
def vadd (u v : Vec2) : Vec2 := (u.1 + v.1, u.2 + v.2)

/-- Vector subtraction on `Vec2`. -/
def vsub (u v : Vec2) : Vec2 := (u.1 - v.1, u.2 - v.2)

/-- Scalar multiplication on `Vec2`. -/
def vsmul (c : ℝ) (u : Vec2) : Vec2 := (c * u.1, c * u.2)

/-- Standard Euclidean dot product on `Vec2`. -/
def dot (u v : Vec2) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Squared Euclidean norm on `Vec2`. -/
def normSq (u : Vec2) : ℝ := dot u u

/-- Squared Euclidean distance on `Vec2`. -/
def distSq (u v : Vec2) : ℝ := normSq (vsub u v)

/-- Counterclockwise 90-degree rotation `J (x, y) = (-y, x)`. -/
def rot90 (u : Vec2) : Vec2 := (-u.2, u.1)

/-- Explicit `2 × 2` real matrix for macroscopic linear strain `A`. -/
structure Mat2 where
  a11 : ℝ
  a12 : ℝ
  a21 : ℝ
  a22 : ℝ

/-- Matrix-vector product `A * u`. -/
def Mat2.mulVec (A : Mat2) (u : Vec2) : Vec2 :=
  (A.a11 * u.1 + A.a12 * u.2, A.a21 * u.1 + A.a22 * u.2)

/-- Trace `tr(A) = a11 + a22` (first-order volume change rate of `I + t A`). -/
def Mat2.trace (A : Mat2) : ℝ := A.a11 + A.a22

/-- Skew-symmetry `A + Aᵀ = 0` (infinitesimal rigid rotation in `so(2)`). -/
def Mat2.isSkewSymm (A : Mat2) : Prop :=
  A.a11 = 0 ∧ A.a22 = 0 ∧ A.a12 + A.a21 = 0

lemma Mat2.isSkewSymm_iff_rot90 (A : Mat2) :
    A.isSkewSymm ↔ ∃ θ : ℝ, ∀ u : Vec2, A.mulVec u = vsmul θ (rot90 u) := by
  constructor
  · rintro ⟨h11, h22, h12⟩
    refine ⟨A.a21, fun u => ?_⟩
    have h12' : A.a12 = -A.a21 := by linarith
    simp only [Mat2.mulVec, vsmul, rot90, h11, h22, h12']
    ext <;> dsimp <;> ring
  · rintro ⟨θ, hθ⟩
    have h1 := hθ (1, 0)
    have h2 := hθ (0, 1)
    simp only [Mat2.mulVec, vsmul, rot90, Prod.mk.injEq] at h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩

@[simp] lemma dot_comm (u v : Vec2) : dot u v = dot v u := by
  unfold dot; ring

@[simp] lemma dot_self (u : Vec2) : dot u u = normSq u := rfl

lemma normSq_nonneg (u : Vec2) : 0 ≤ normSq u := by
  unfold normSq dot
  nlinarith [sq_nonneg u.1, sq_nonneg u.2]

lemma normSq_eq_zero_iff (u : Vec2) : normSq u = 0 ↔ u = (0, 0) := by
  unfold normSq dot
  constructor
  · intro h
    have h1 : u.1 = 0 := by nlinarith
    have h2 : u.2 = 0 := by nlinarith
    exact Prod.ext h1 h2
  · rintro rfl; norm_num

lemma distSq_symm (u v : Vec2) : distSq u v = distSq v u := by
  unfold distSq normSq dot vsub; ring

lemma distSq_nonneg (u v : Vec2) : 0 ≤ distSq u v := normSq_nonneg _

lemma distSq_eq_zero_iff (u v : Vec2) : distSq u v = 0 ↔ u = v := by
  unfold distSq
  rw [normSq_eq_zero_iff]
  unfold vsub
  constructor
  · intro h
    have h1 : u.1 - v.1 = 0 := congrArg Prod.fst h
    have h2 : u.2 - v.2 = 0 := congrArg Prod.snd h
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl; simp

@[simp] lemma dot_rot90_self (u : Vec2) : dot u (rot90 u) = 0 := by
  unfold dot rot90; ring

lemma dot_vadd_right (u v w : Vec2) : dot u (vadd v w) = dot u v + dot u w := by
  unfold dot vadd; ring

lemma dot_vsub_right (u v w : Vec2) : dot u (vsub v w) = dot u v - dot u w := by
  unfold dot vsub; ring

lemma dot_vsmul_right (c : ℝ) (u v : Vec2) : dot u (vsmul c v) = c * dot u v := by
  unfold dot vsmul; ring

lemma dot_vsmul_left (c : ℝ) (u v : Vec2) : dot (vsmul c u) v = c * dot u v := by
  unfold dot vsmul; ring

/-- Canonical map from `Vec2` to Mathlib's `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2ToEuc (u : Vec2) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u.1, u.2]

/-- Exact isometric correspondence between `distSq` on `Vec2` and `dist` on `EuclideanSpace ℝ (Fin 2)`. -/
lemma dist_vec2ToEuc (u v : Vec2) :
    dist (vec2ToEuc u) (vec2ToEuc v) = Real.sqrt (distSq u v) := by
  rw [EuclideanSpace.dist_eq]
  simp only [vec2ToEuc, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  unfold distSq normSq dot vsub
  congr 1
  simp [EuclideanSpace.equiv]
  ring

lemma one_le_dist_vec2ToEuc_iff (u v : Vec2) :
    1 ≤ dist (vec2ToEuc u) (vec2ToEuc v) ↔ 1 ≤ distSq u v := by
  rw [dist_vec2ToEuc]
  constructor
  · intro h
    have h2 : (1 : ℝ) ^ 2 ≤ (Real.sqrt (distSq u v)) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (distSq_nonneg u v), one_pow] at h2
  · intro h
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt (distSq u v) := Real.sqrt_le_sqrt h

lemma dist_vec2ToEuc_lt_one_iff (u v : Vec2) :
    dist (vec2ToEuc u) (vec2ToEuc v) < 1 ↔ distSq u v < 1 := by
  rw [dist_vec2ToEuc]
  constructor
  · intro h
    have h0 : 0 ≤ Real.sqrt (distSq u v) := Real.sqrt_nonneg _
    have h2 : (Real.sqrt (distSq u v)) ^ 2 < 1 ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (distSq_nonneg u v), one_pow] at h2
  · intro h
    have h1 : Real.sqrt (distSq u v) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (distSq_nonneg u v) h
    simpa using h1

/-! ### Packing, Saturation, and Jamming Definitions -/

/-- A valid packing of identical unit-diameter spheres (radius 1/2): distinct centers have
Euclidean distance at least `1`. -/
def IsSpherePacking (X : Set Vec2) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ distSq p q

/-- Saturated (maximal) packing: no additional unit-diameter sphere can be inserted anywhere
in `ℝ²` without overlapping an existing sphere. -/
def IsSaturated (X : Set Vec2) : Prop :=
  ∀ x : Vec2, ∃ p ∈ X, distSq x p < 1

/-- Uniformly saturated packing: covering radius strictly bounded away from `1`. -/
def IsUniformlySaturated (X : Set Vec2) : Prop :=
  ∃ ρ : ℝ, ρ < 1 ∧ ∀ x : Vec2, ∃ p ∈ X, distSq x p ≤ ρ

lemma IsUniformlySaturated.isSaturated {X : Set Vec2} (h : IsUniformlySaturated X) :
    IsSaturated X := by
  rcases h with ⟨ρ, hρ, hcov⟩
  intro x
  rcases hcov x with ⟨p, hp, hdist⟩
  exact ⟨p, hp, lt_of_le_of_lt hdist hρ⟩

/-- Two spheres in `X` are in contact if their center distance equals `1`. -/
def IsContact (X : Set Vec2) (p q : Vec2) : Prop :=
  p ∈ X ∧ q ∈ X ∧ distSq p q = 1

/-- First-order (infinitesimal) non-overlapping motion of the packing `X`:
every contact pair `(p, q)` has non-decreasing squared distance to first order. -/
def IsInfinitesimalFlex (X : Set Vec2) (v : Vec2 → Vec2) : Prop :=
  ∀ p q : Vec2, IsContact X p q → 0 ≤ dot (vsub q p) (vsub (v q) (v p))

/-- **Locally jammed (zero rattlers)**: no single sphere can undergo a nontrivial
infinitesimal displacement while all other spheres remain fixed. -/
def IsLocallyJammed (X : Set Vec2) : Prop :=
  ∀ p ∈ X, ∀ w : Vec2,
    (∀ q : Vec2, IsContact X p q → 0 ≤ dot (vsub p q) w) → w = (0, 0)

/-- **Collectively jammed**: no finite subset of spheres can undergo a nontrivial
infinitesimal collective displacement while all remaining spheres stay fixed. -/
def IsCollectivelyJammed (X : Set Vec2) : Prop :=
  ∀ (F : Finset Vec2) (v : Vec2 → Vec2),
    IsInfinitesimalFlex X v →
    (∀ p ∈ X, p ∉ F → v p = (0, 0)) →
    ∀ p ∈ X, v p = (0, 0)

/-- **Globally strictly jammed** (Donev–Torquato–Stillinger–Connelly):
under any macroscopic non-volume-increasing linear strain `A` (`tr(A) ≤ 0`) coupled with any
uniformly bounded microscopic displacement field `u : Vec2 → Vec2`, if `v(p) = A p + u(p)`
preserves all contact distances to first order, then `A` must be an infinitesimal rigid
rotation (`A + Aᵀ = 0`). -/
def IsGloballyStrictlyJammed (X : Set Vec2) : Prop :=
  ∀ (A : Mat2) (u : Vec2 → Vec2) (M : ℝ),
    A.trace ≤ 0 →
    (∀ p ∈ X, normSq (u p) ≤ M) →
    IsInfinitesimalFlex X (fun p => vadd (A.mulVec p) (u p)) →
    A.isSkewSymm

/-- Combined strict jamming predicate incorporating local (no rattlers), collective
(all finite subsets), and global macroscopic boundary-deformation stability. -/
def IsStrictlyJammed (X : Set Vec2) : Prop :=
  IsLocallyJammed X ∧ IsCollectivelyJammed X ∧ IsGloballyStrictlyJammed X

/-- Differentiating a smooth (`C¹`) hard-sphere packing motion at `t = 0` yields an
infinitesimal flex: if `‖γ(t, q) - γ(t, p)‖² ≥ 1` for all `t ≥ 0` with `γ(0, p) = p` and
`distSq p q = 1`, then `⟨q - p, v(q) - v(p)⟩ ≥ 0`. -/
lemma hasDerivAt_flex_of_packing_curve
    {X : Set Vec2} {γ : ℝ → Vec2 → Vec2} {v : Vec2 → Vec2}
    (h0 : ∀ p ∈ X, γ 0 p = p)
    (hderiv : ∀ p ∈ X,
      HasDerivAt (fun t => (γ t p).1) (v p).1 0 ∧
      HasDerivAt (fun t => (γ t p).2) (v p).2 0)
    (hpack : ∀ t ≥ 0, ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ distSq (γ t p) (γ t q)) :
    IsInfinitesimalFlex X v := by
  intro p q ⟨hp, hq, hdist⟩
  have hpq : p ≠ q := by
    intro heq
    subst heq
    have : distSq p p = 0 := (distSq_eq_zero_iff p p).2 rfl
    linarith
  have hd1 := (hderiv q hq).1.sub (hderiv p hp).1
  have hd2 := (hderiv q hq).2.sub (hderiv p hp).2
  have hsq1 : HasDerivAt (fun t => ((γ t q).1 - (γ t p).1) ^ 2)
      (2 * ((γ 0 q).1 - (γ 0 p).1) * ((v q).1 - (v p).1)) 0 := by
    have h := hd1.pow 2
    convert h using 1
    simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hsq2 : HasDerivAt (fun t => ((γ t q).2 - (γ t p).2) ^ 2)
      (2 * ((γ 0 q).2 - (γ 0 p).2) * ((v q).2 - (v p).2)) 0 := by
    have h := hd2.pow 2
    convert h using 1
    simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hsum : HasDerivAt
      (fun t => ((γ t q).1 - (γ t p).1) ^ 2 + ((γ t q).2 - (γ t p).2) ^ 2)
      (2 * (q.1 - p.1) * ((v q).1 - (v p).1) + 2 * (q.2 - p.2) * ((v q).2 - (v p).2)) 0 := by
    have h := hsq1.add hsq2
    rw [h0 p hp, h0 q hq] at h
    exact h
  have hval0 : ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) = 1 := by
    have : distSq q p = 1 := by rw [distSq_symm]; exact hdist
    unfold distSq normSq dot vsub at this
    linarith
  have hf_ge : ∀ t ≥ 0, 1 ≤ ((γ t q).1 - (γ t p).1) ^ 2 + ((γ t q).2 - (γ t p).2) ^ 2 := by
    intro t ht
    have := hpack t ht p hp q hq hpq
    rw [distSq_symm] at this
    unfold distSq normSq dot vsub at this
    linarith
  have hslope_nhds := (hasDerivAt_iff_tendsto_slope_zero.mp hsum)
  have hslope : Filter.Tendsto
      (fun t : ℝ => (((γ t q).1 - (γ t p).1) ^ 2 + ((γ t q).2 - (γ t p).2) ^ 2 - 1) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * (q.1 - p.1) * ((v q).1 - (v p).1) + 2 * (q.2 - p.2) * ((v q).2 - (v p).2))) := by
    have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) ({0}ᶜ) :=
      nhdsWithin_mono 0 (fun t (ht : 0 < t) => ne_of_gt ht)
    have h1 := hslope_nhds.mono_left hsub
    refine h1.congr (fun t => ?_)
    simp only [smul_eq_mul, zero_add, h0 p hp, h0 q hq, hval0, inv_mul_eq_div]
  have hnonneg : 0 ≤ 2 * (q.1 - p.1) * ((v q).1 - (v p).1) +
      2 * (q.2 - p.2) * ((v q).2 - (v p).2) := by
    apply ge_of_tendsto hslope
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hnum : 0 ≤ ((γ t q).1 - (γ t p).1) ^ 2 + ((γ t q).2 - (γ t p).2) ^ 2 - 1 := by
      linarith [hf_ge t (le_of_lt ht0)]
    exact div_nonneg hnum (le_of_lt ht0)
  unfold dot vsub
  linarith

end TorquatoStillinger
