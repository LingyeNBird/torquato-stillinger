module

public import TorquatoStillinger.Defs

@[expose] public section

/-!
# Why global strict jamming constrains only the macroscopic strain

In `IsGloballyStrictlyJammed` the conclusion is only that the macroscopic strain `A` is an
infinitesimal rotation; the bounded microscopic field `u` is not required to be trivial.
This file shows that the stronger requirement, with `u` also constant on the packing, is
unsatisfiable by **every** saturated packing (in particular by the triangular lattice). Rigidly lifting the
half-plane above a horizontal line is a bounded first-order motion: every contact across the
line opens and every other contact is unchanged.
-/

namespace TorquatoStillinger

/-- Strengthened (unsatisfiable) variant of global strict jamming: every contact-preserving
first-order motion `A p + u p` with `tr A ≤ 0` and `u` bounded has `A` skew-symmetric **and**
`u` constant on `X`. -/
def IsGloballyStrictlyJammedStrong (X : Set Vec2) : Prop :=
  ∀ (A : Mat2) (u : Vec2 → Vec2) (M : ℝ),
    A.trace ≤ 0 →
    (∀ p ∈ X, normSq (u p) ≤ M) →
    IsInfinitesimalFlex X (fun p => vadd (A.mulVec p) (u p)) →
    A.isSkewSymm ∧ ∀ p ∈ X, ∀ q ∈ X, u p = u q

/-- No saturated set of centres satisfies the strengthened variant: lifting the half-plane
above a sphere centre is a bounded, non-constant first-order flex with zero strain. -/
theorem not_isGloballyStrictlyJammedStrong_of_isSaturated (X : Set Vec2) (hX : IsSaturated X) :
    ¬ IsGloballyStrictlyJammedStrong X := by
  intro h
  obtain ⟨p0, hp0, -⟩ := hX (0, 0)
  obtain ⟨p1, hp1, hd⟩ := hX (p0.1, p0.2 + 3)
  have hy : p0.2 < p1.2 := by
    unfold distSq normSq dot vsub at hd
    by_contra hle'
    have hle : p1.2 ≤ p0.2 := not_lt.mp hle'
    nlinarith [mul_self_nonneg (p0.1 - p1.1), mul_self_nonneg (p0.2 + 3 - p1.2)]
  let u : Vec2 → Vec2 := fun p => if p0.2 < p.2 then (0, 1) else (0, 0)
  let A : Mat2 := ⟨0, 0, 0, 0⟩
  have hflex : IsInfinitesimalFlex X (fun p => vadd (A.mulVec p) (u p)) := by
    intro p q _
    by_cases hp : p0.2 < p.2 <;> by_cases hq : p0.2 < q.2 <;>
      simp only [u, A, hp, hq, if_true, if_false, vadd, Mat2.mulVec, dot, vsub] <;>
      nlinarith
  have hb : ∀ p ∈ X, normSq (u p) ≤ 1 := by
    intro p _
    by_cases hp : p0.2 < p.2 <;> simp [u, hp, normSq, dot]
  obtain ⟨-, hc⟩ := h A u 1 (by simp [A, Mat2.trace]) hb hflex
  have h10 := hc p1 hp1 p0 hp0
  simp [u, hy] at h10

end TorquatoStillinger
