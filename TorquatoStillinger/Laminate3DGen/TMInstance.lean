module

public import TorquatoStillinger.Laminate3DGen.Main
public import TorquatoStillinger.Laminate3DTM.Main

@[expose] public section


/-!
# The Thue–Morse stacking as an instance of the general criterion

`lam3D_TM_hyperuniform'` re-derives the hyperuniformity of the 3D Thue–Morse laminate from
`isHyperuniform3_of_vertical` and the vertical estimate `vert_bound`.
-/

namespace TorquatoStillinger.Gen3

noncomputable section

/-- The Thue–Morse stacking. -/
def stackTM : Stack where
  Y3 := TM3.Y3
  zero := TM3.Y3_zero
  succ_ge := TM3.Y3_succ_ge
  G := hB
  step_le := TM3.Y3_step_le

theorem lam3D_TM_hyperuniform' : IsHyperuniform3 (lam3D stackTM) := by
  refine isHyperuniform3_of_vertical stackTM (fun R => kap2 * (8 * R ^ 3 / (3 * TM3.lamTM))) (fun ε hε => ?_)
  have hk := kap2_pos
  have hCv : 0 ≤ TM3.Cv := by
    unfold TM3.Cv; have := TM3.lamTM_pos; have := abs_nonneg TM3.dTM; positivity
  refine ⟨max 1 ((kap2 * TM3.Cv / ε) ^ 2), fun R hR y B hB => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hB2 : 2 ≤ B := by
    have : (1 : ℝ) < B := by linarith [abs_nonneg y]
    have : 1 < B := by exact_mod_cast this
    omega
  have h := TM3.vert_bound hR1 (le_refl |y|) B hB hB2
  have hS : Svert stackTM R B y = TM3.Svert R B y := rfl
  rw [hS, show kap2 * TM3.Svert R B y - kap2 * (8 * R ^ 3 / (3 * TM3.lamTM)) =
    kap2 * (TM3.Svert R B y - 8 * R ^ 3 / (3 * TM3.lamTM)) by ring, abs_mul, abs_of_pos hk]
  have hsq : kap2 * TM3.Cv / ε ≤ Real.sqrt R := by
    rw [show kap2 * TM3.Cv / ε = Real.sqrt ((kap2 * TM3.Cv / ε) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hR)
  have h1 : kap2 * TM3.Cv ≤ ε * Real.sqrt R := by rw [div_le_iff₀ hε] at hsq; linarith
  calc kap2 * |TM3.Svert R B y - 8 * R ^ 3 / (3 * TM3.lamTM)| ≤ kap2 * (TM3.Cv * R) :=
        mul_le_mul_of_nonneg_left h hk.le
    _ = (kap2 * TM3.Cv) * R := by ring
    _ ≤ (ε * Real.sqrt R) * R := mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = ε * (R * Real.sqrt R) := by ring

end

end TorquatoStillinger.Gen3
