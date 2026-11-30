module

public import TorquatoStillinger.Pisot.VarUpper

@[expose] public section


/-!
# Period doubling: logarithmic upper bound on the variance

With `Kcov R ≤ 2^K` (so `K ≈ log₂ R`), the window discrepancies are `≤ dψ((4/3)K + 1)`, and
`var_upper` gives `σ²(R) ≤ 2 (C₁ R + C₂ K R)² + 64000 R^{3/2} = O(R² log² R)`.
Together with `periodDoubling_not_hyperuniform` (`σ² ≥ c R²` along `R = 4^{N-2}`), the critical
laminate sits between `R²` and `R² log² R`.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

theorem periodDoubling_variance_upper (K : ℕ) (R : ℝ) (hR : 1 ≤ R) (hK : Kcov R ≤ 2 ^ K) :
    ∃ M1 : ℝ, ∀ M ≥ M1, boxSpatialVar (Sigma7Packing ωPD) M R (lamPD * ∫ t in (-R)..R, chordLen R t) ≤
      2 * ((18 + lamPD * hB) * (8 * (2 * R / L)) + dPsi * (4 / 3 * K + 1) * (6 * (2 * R / L))) ^ 2 +
        64000 * (R * Real.sqrt R) := by
  apply var_upper ωPD lamPD lamPD_nonneg R hR
  intro n0 k hk
  rw [psi_window_pd, abs_mul, abs_of_pos dPsi_pos]
  exact mul_le_mul_of_nonneg_left (bcnt_disc K k (le_trans hk hK) _) dPsi_pos.le

end

end TorquatoStillinger
