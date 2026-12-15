module

public import TorquatoStillinger.Main
public import TorquatoStillinger.StrongJamming
public import TorquatoStillinger.NonPisot.BanachDensity

@[expose] public section

/-!
# Proved solution

The proof development lives in `TorquatoStillinger/`; the two theorems below have exactly the
statements of their counterparts in `Challenge.lean` (witnessed by the linearly repetitive,
Delone-repetitive, uniform-Banach-density non-Pisot substitution packing `Sigma7Packing omegaSub`),
and `not_isGloballyStrictlyJammedStrong_of_isSaturated` is re-exported verbatim via
`public import TorquatoStillinger.StrongJamming`.
-/

namespace TorquatoStillinger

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
  obtain ⟨hinf, hpack, husat, hsat, hjam, hdec, hbanach, hrho, hrep, hnot⟩ :=
    disproof_nonPisot_banach_repetitive
  refine ⟨Sigma7Packing omegaSub, hinf, hpack, husat, hsat, hjam, ?_,
    ⟨rhoBarSub, hrho, hbanach⟩, hrep, hnot⟩
  refine ⟨(1 : ℕ) * L, by simpa using L_pos, hdec 1 one_pos⟩

theorem original_torquato_stillinger_conjecture_false :
    ¬ ∀ X : Set Vec2, X.Infinite → IsSpherePacking X → IsSaturated X → IsStrictlyJammed X →
      IsHyperuniformDeterministic X := by
  intro h
  obtain ⟨X, hinf, hpack, -, hsat, hjam, -, -, -, hnot⟩ :=
    exists_strictlyJammed_saturated_not_hyperuniform
  exact hnot (h X hinf hpack hsat hjam)

end TorquatoStillinger
