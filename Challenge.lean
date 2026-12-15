module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# The original Torquato–Stillinger conjecture is false (in dimension 2)

Torquato & Stillinger (*Phys. Rev. E* **68**, 041113, 2003) conjectured that every strictly jammed,
saturated infinite packing of identical spheres is hyperuniform.

This file is the audited statement surface. Points of the plane are `Vec2 = ℝ × ℝ` with the
explicit Euclidean squared distance `distSq`. Sphere centres form a set `X : Set Vec2` of
identical spheres of unit diameter. The notions used are:

* *packing*: distinct centres are at distance `≥ 1`;
* *saturated*: no further unit-diameter sphere fits anywhere;
* *strictly jammed*: three conditions together.
  - Local jamming: no rattlers.
  - Collective jamming: no finite subset can move.
  - Global strict jamming (Donev–Torquato–Stillinger–Connelly): every first-order motion
    `v(p) = A p + u(p)`, with `tr A ≤ 0` and `u` bounded, that preserves all contacts has
    `A + Aᵀ = 0`.
  - Horizontally periodic, vertically decaying strict jamming (`IsDecayingStrictlyJammed`):
    every contact-preserving first-order motion `A p + u(p)` with `tr A ≤ 0`, `u` horizontally
    periodic with period `T₁`, and `u(p) → 0` as `|p.2| → ∞` forces BOTH `A + Aᵀ = 0` AND
    `u ≡ 0` on `X`.
* *uniform Banach density* (`HasUniformBanachDensity`): the density in `[x.1 - M, x.1 + M] ×
  [x.2 - M, x.2 + M]` converges to `ρ > 0` as `M → ∞`, uniformly over all window centres `x ∈ ℝ²`.
* *Delone repetitivity* (`IsDeloneRepetitive`): every `R`-box patch reappears as an exact translate
  within a bounded distance `ρ(R)` of every point of `ℝ²`.
* *hyperuniform*: the number variance in disks of radius `R`, averaged over centres in a large
  box, grows more slowly than the window area `R²`.

All definitions below are copied verbatim from the proof development
(`TorquatoStillinger/Defs.lean`, `TorquatoStillinger/NonHyperuniform.lean`,
`TorquatoStillinger/StrongJamming.lean`, `TorquatoStillinger/PeriodicJamming.lean`,
`TorquatoStillinger/NonPisot/BanachDensity.lean`).
-/

namespace TorquatoStillinger.Challenge

/-- Two-dimensional Euclidean vectors represented as pairs `(x, y) ∈ ℝ × ℝ`. -/
abbrev Vec2 := ℝ × ℝ

/-- Vector addition on `Vec2`. -/
def vadd (u v : Vec2) : Vec2 := (u.1 + v.1, u.2 + v.2)

/-- Vector subtraction on `Vec2`. -/
def vsub (u v : Vec2) : Vec2 := (u.1 - v.1, u.2 - v.2)

/-- Standard Euclidean dot product on `Vec2`. -/
def dot (u v : Vec2) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Squared Euclidean norm on `Vec2`. -/
def normSq (u : Vec2) : ℝ := dot u u

/-- Squared Euclidean distance on `Vec2`. -/
def distSq (u v : Vec2) : ℝ := normSq (vsub u v)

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

/-- **Horizontally periodic, vertically decaying strict jamming**:
under any macroscopic non-volume-increasing linear strain `A` (`tr(A) ≤ 0`) and any microscopic
displacement field `u` that is horizontally `T₁`-periodic on `X` and decays to `0` as `|p.2| → ∞`,
every contact-preserving first-order motion `v(p) = A p + u(p)` forces `A` skew-symmetric **and**
`u ≡ 0` on `X`. -/
def IsDecayingStrictlyJammed (X : Set Vec2) (T₁ : ℝ) : Prop :=
  ∀ (A : Mat2) (u : Vec2 → Vec2),
    A.trace ≤ 0 →
    (∀ p ∈ X, u (p.1 + T₁, p.2) = u p) →
    (∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ p ∈ X, Y ≤ |p.2| → normSq (u p) ≤ ε) →
    IsInfinitesimalFlex X (fun p => vadd (A.mulVec p) (u p)) →
    A.isSkewSymm ∧ ∀ p ∈ X, u p = (0, 0)

/-- **Uniform Banach density** of a point set `X ⊆ ℝ²`: the point density inside `2M × 2M`
squares converges to `ρ` as `M → ∞` **uniformly over all window centres `x ∈ ℝ²`**. -/
def HasUniformBanachDensity (X : Set Vec2) (ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ x : Vec2,
    |((X ∩ (Set.Icc (x.1 - M) (x.1 + M) ×ˢ Set.Icc (x.2 - M) (x.2 + M))).ncard : ℝ) / (2 * M) ^ 2 - ρ| ≤ ε

/-- **Delone repetitivity** of a point set `X ⊆ ℝ²`: for every patch radius `R ≥ 0`, there is a
repetitivity radius `ρ` such that every `R`-box patch around any centre `c` reappears as an exact
translate within `L∞`-distance `ρ` of every point `d ∈ ℝ²`. -/
def IsDeloneRepetitive (X : Set Vec2) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ ρ : ℝ, ∀ c d : Vec2, ∃ t : Vec2,
    |c.1 + t.1 - d.1| ≤ ρ ∧ |c.2 + t.2 - d.2| ≤ ρ ∧
    ∀ x : Vec2, |x.1 - c.1| ≤ R → |x.2 - c.2| ≤ R →
      (x ∈ X ↔ (x.1 + t.1, x.2 + t.2) ∈ X)

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The closed disk of radius `R` centred at `x` (for `R ≥ 0`). -/
def closedDisk (x : Vec2) (R : ℝ) : Set Vec2 :=
  {p : Vec2 | distSq p x ≤ R ^ 2}

/-- Points of `X` falling inside the closed disk of radius `R` centered at `x`. -/
def ballSet (X : Set Vec2) (x : Vec2) (R : ℝ) : Set Vec2 :=
  X ∩ closedDisk x R

/-- Exact number of points of `X` inside the closed disk `B(x, R)`. -/
noncomputable def ballCount (X : Set Vec2) (x : Vec2) (R : ℝ) : ℕ :=
  (ballSet X x R).ncard

/-- Spatial number variance over the square `[-M, M]²` for spherical windows of radius `R`
and any candidate mean `μ : ℝ`. -/
noncomputable def boxSpatialVar (X : Set Vec2) (M R μ : ℝ) : ℝ :=
  (1 / (2 * M) ^ 2) * ∫ x in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M),
    ((ballCount X x R : ℝ) - μ) ^ 2

/-- Standard deterministic hyperuniformity predicate (Torquato–Stillinger 2003):
there exists a candidate mean function `μ : ℝ → ℝ` (typically `ρ̄ π R²`) such that
the asymptotic spatial number variance grows strictly slower than window area `R²`, i.e.,
for every `ε > 0`, eventually in `R`, for arbitrarily large `M`, `boxSpatialVar X M R (μ R) ≤ ε R²`. -/
def IsHyperuniformDeterministic (X : Set Vec2) : Prop :=
  ∃ μ : ℝ → ℝ, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀,
    ∀ M₀ : ℝ, ∃ M ≥ M₀, boxSpatialVar X M R (μ R) ≤ ε * R ^ 2

/-- **Counterexample.** There is an infinite packing of identical unit-diameter disks in the
plane that is uniformly saturated (covering radius `< 1`), strictly jammed (locally,
collectively, globally, and under horizontally periodic vertically decaying fields with `u ≡ 0`),
has a positive **uniform Banach density** (uniform over all window centres), is **Delone
repetitive**, and is **not** hyperuniform. -/
theorem exists_strictlyJammed_saturated_not_hyperuniform :
    ∃ X : Set Vec2,
      X.Infinite ∧
      IsSpherePacking X ∧
      IsUniformlySaturated X ∧
      IsSaturated X ∧
      IsStrictlyJammed X ∧
      (∃ T₁ : ℝ, 0 < T₁ ∧ IsDecayingStrictlyJammed X T₁) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ HasUniformBanachDensity X ρ) ∧
      IsDeloneRepetitive X ∧
      ¬ IsHyperuniformDeterministic X := by
  sorry

/-- **The original Torquato–Stillinger (2003) conjecture is false** in `ℝ²`: it is not true
that every infinite, saturated, strictly jammed packing of identical spheres is hyperuniform. -/
theorem original_torquato_stillinger_conjecture_false :
    ¬ ∀ X : Set Vec2, X.Infinite → IsSpherePacking X → IsSaturated X → IsStrictlyJammed X →
      IsHyperuniformDeterministic X := by
  sorry

/-- Strengthened (unsatisfiable) variant of global strict jamming: every contact-preserving
first-order motion `A p + u p` with `tr A ≤ 0` and `u` bounded has `A` skew-symmetric **and**
`u` constant on `X`. -/
def IsGloballyStrictlyJammedStrong (X : Set Vec2) : Prop :=
  ∀ (A : Mat2) (u : Vec2 → Vec2) (M : ℝ),
    A.trace ≤ 0 →
    (∀ p ∈ X, normSq (u p) ≤ M) →
    IsInfinitesimalFlex X (fun p => vadd (A.mulVec p) (u p)) →
    A.isSkewSymm ∧ ∀ p ∈ X, ∀ q ∈ X, u p = u q

/-- **Why `IsGloballyStrictlyJammed` constrains only the strain `A`.** Requiring the bounded
microscopic field `u` to be trivial as well is impossible for *every* saturated packing (for
example the triangular lattice): rigidly lifting the half-plane above a sphere centre is a bounded
first-order motion with zero strain that opens every contact across the line and preserves all
others. -/
theorem not_isGloballyStrictlyJammedStrong_of_isSaturated (X : Set Vec2) (hX : IsSaturated X) :
    ¬ IsGloballyStrictlyJammedStrong X := by
  sorry

end TorquatoStillinger.Challenge
