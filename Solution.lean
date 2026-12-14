module

public import TorquatoStillinger.Main
public import TorquatoStillinger.StrongJamming

@[expose] public section

/-!
# Proved solution

The proof development lives in `TorquatoStillinger/`; the two theorems below have exactly the
statements of their counterparts in `Challenge.lean`, and `not_isGloballyStrictlyJammedStrong_of_isSaturated`
is re-exported verbatim via `public import TorquatoStillinger.StrongJamming`.
-/

namespace TorquatoStillinger

open Filter

theorem exists_strictlyJammed_saturated_not_hyperuniform :
    ∃ X : Set Vec2,
      X.Infinite ∧
      IsSpherePacking X ∧
      IsUniformlySaturated X ∧
      IsSaturated X ∧
      IsStrictlyJammed X ∧
      (∃ ρ : ℝ, 0 < ρ ∧ Tendsto
        (fun M : ℝ => ((X ∩ (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)).ncard : ℝ) / (2 * M) ^ 2)
        atTop (nhds ρ)) ∧
      ¬ IsHyperuniformDeterministic X :=
  ⟨Sigma7Packing ω_run,
   sigma7_infinite ω_run,
   sigma7_isSpherePacking ω_run,
   sigma7_isUniformlySaturated ω_run,
   sigma7_isSaturated ω_run,
   sigma7_strictlyJammed ω_run,
   ⟨rhoBarRun, by unfold rhoBarRun; have := L_pos; have := hA_pos; have := hB_pos; positivity,
     omega_run_has_uniform_density⟩,
   omega_run_not_hyperuniform⟩

theorem original_torquato_stillinger_conjecture_false :
    ¬ ∀ X : Set Vec2, X.Infinite → IsSpherePacking X → IsSaturated X → IsStrictlyJammed X →
      IsHyperuniformDeterministic X := by
  intro h
  obtain ⟨X, hinf, hpack, -, hsat, hjam, -, hnot⟩ := exists_strictlyJammed_saturated_not_hyperuniform
  exact hnot (h X hinf hpack hsat hjam)

end TorquatoStillinger
