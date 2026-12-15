module

public import TorquatoStillinger.Main
public import TorquatoStillinger.StrongJamming
public import TorquatoStillinger.PeriodicJamming
public import TorquatoStillinger.StationaryBernoulli
public import TorquatoStillinger.NonPisot.Main
public import TorquatoStillinger.NonPisot.PackingRepetitive
public import TorquatoStillinger.NonPisot.BanachDensity
public import TorquatoStillinger.Pisot.Instances
public import TorquatoStillinger.Pisot.FibTwoSided
public import TorquatoStillinger.Pisot.Local
public import TorquatoStillinger.Pisot.PDMain
public import TorquatoStillinger.Pisot.NonPisotOrder
public import TorquatoStillinger.Pisot.PDOrder
public import TorquatoStillinger.Pisot.PDSharpMain
public import TorquatoStillinger.Pisot.PisotRate
public import TorquatoStillinger.Pisot.PisotRateLog
public import TorquatoStillinger.Laminate3D.Main
public import TorquatoStillinger.Kendall.Parseval
public import TorquatoStillinger.Laminate3D.PlaneKendall
public import TorquatoStillinger.Laminate3DQ2.Main
public import TorquatoStillinger.Kendall.HorizLS
public import TorquatoStillinger.Kendall.Ball3
public import TorquatoStillinger.Kendall.Horiz3
public import TorquatoStillinger.Laminate3DTM.Main
public import TorquatoStillinger.Laminate3DGen.TMInstance
public import TorquatoStillinger.Laminate3DGen.FibInstance
public import TorquatoStillinger.Laminate3DGeneric.Main

@[expose] public section


/-!
# Axiom Audit for the Disproof of the Original Torquato–Stillinger Conjecture

Verifies that all 168 core, extension, and headline declarations depend ONLY on the three standard
Lean 4 / Mathlib foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) —
zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms.

Run with:
```bash
lake --old env lean -M 7168 -j 2 Audit.lean
```
-/

-- Packing & Uniform Saturation
#print axioms TorquatoStillinger.sitePos_distSq_ge_one
#print axioms TorquatoStillinger.sitePos_injective
#print axioms TorquatoStillinger.sigma7_isSpherePacking
#print axioms TorquatoStillinger.sigma7_infinite
#print axioms TorquatoStillinger.sigma7_isUniformlySaturated
#print axioms TorquatoStillinger.sigma7_isSaturated

-- Positive Isotropic Self-Stress
#print axioms TorquatoStillinger.equilibrium_at_site
#print axioms TorquatoStillinger.block_stress_isotropic

-- Local, Collective, and Global Strict Jamming
#print axioms TorquatoStillinger.sigma7_locallyJammed
#print axioms TorquatoStillinger.sigma7_barRigid
#print axioms TorquatoStillinger.sigma7_collectivelyJammed
#print axioms TorquatoStillinger.sigma7_globallyStrictlyJammed
#print axioms TorquatoStillinger.sigma7_strictlyJammed
#print axioms TorquatoStillinger.sigma7_strictlyJammed_of_curve
#print axioms TorquatoStillinger.sigma7_periodicStrictlyJammed
#print axioms TorquatoStillinger.sigma7_decayingStrictlyJammed

-- Non-Hyperuniformity (Deterministic Ω(R⁴) & i.i.d. Bernoulli Ω(R³))
#print axioms TorquatoStillinger.ballCount_pure_region
#print axioms TorquatoStillinger.omega_run_variance_lower_bound
#print axioms TorquatoStillinger.omega_run_has_uniform_density
#print axioms TorquatoStillinger.omega_run_not_hyperuniform
#print axioms TorquatoStillinger.boolCube_var_ge
#print axioms TorquatoStillinger.bernoulli_ensemble_var_ge_cubic
#print axioms TorquatoStillinger.bernoulli_ensemble_not_hyperuniform

-- Headline Disproof Theorems (Vec2, EuclideanSpace ℝ (Fin 2), and Random Ensemble)
#print axioms TorquatoStillinger.sigma7_family_strictlyJammed_and_saturated
#print axioms TorquatoStillinger.disproof_original_torquato_stillinger_deterministic
#print axioms TorquatoStillinger.disproof_original_torquato_stillinger_euclidean
#print axioms TorquatoStillinger.disproof_original_torquato_stillinger_random

-- Stationary Bi-Infinite i.i.d. Bernoulli Point Process (Palm Inversion, Proposition 3.6)
#print axioms TorquatoStillinger.statMeasure_isProbabilityMeasure
#print axioms TorquatoStillinger.statPacking_universal
#print axioms TorquatoStillinger.iidSeqMeasure_shift_measurePreserving
#print axioms TorquatoStillinger.statMeasure_shift_measurePreserving
#print axioms TorquatoStillinger.statPacking_shift
#print axioms TorquatoStillinger.statMeasure_map_ballCount
#print axioms TorquatoStillinger.statBallCount_mean
#print axioms TorquatoStillinger.horizAvgBallCountAt_flip_ge
#print axioms TorquatoStillinger.stationary_bernoulli_var_ge_cubic
#print axioms TorquatoStillinger.stationary_bernoulli_var_eq_shift
#print axioms TorquatoStillinger.stationary_bernoulli_not_hyperuniform
#print axioms TorquatoStillinger.disproof_stationary_bernoulli

-- Non-Pisot substitution counterexample (repetitive slab order, a ↦ abbbb, b ↦ a)
#print axioms TorquatoStillinger.wsum_psi_substN
#print axioms TorquatoStillinger.strict_prefix_bound
#print axioms TorquatoStillinger.ballCount_rows
#print axioms TorquatoStillinger.block_reduction
#print axioms TorquatoStillinger.word_abel
#print axioms TorquatoStillinger.certPlus
#print axioms TorquatoStillinger.certMinus
#print axioms TorquatoStillinger.count_on_window
#print axioms TorquatoStillinger.omegaSub_variance_lower_bound
#print axioms TorquatoStillinger.omegaSub_not_hyperuniform
#print axioms TorquatoStillinger.disproof_nonPisot_substitution

-- Two-sided repetitivity (legality, linear repetitivity, Delone repetitivity of the point set)
#print axioms TorquatoStillinger.omegaSub_legal
#print axioms TorquatoStillinger.omegaSub_linearly_repetitive
#print axioms TorquatoStillinger.omegaSub_packing_repetitive
#print axioms TorquatoStillinger.disproof_nonPisot_repetitive
#print axioms TorquatoStillinger.betaSub_bounds
#print axioms TorquatoStillinger.omegaSub_uniform_banach_density_rate
#print axioms TorquatoStillinger.omegaSub_has_uniform_banach_density
#print axioms TorquatoStillinger.omegaSub_has_centered_box_density
#print axioms TorquatoStillinger.omegaSub_isDeloneRepetitive
#print axioms TorquatoStillinger.disproof_nonPisot_banach_repetitive

-- Pisot direction: hyperuniformity criterion and instances
#print axioms TorquatoStillinger.vdc1
#print axioms TorquatoStillinger.pairCorr_bound
#print axioms TorquatoStillinger.ballCount_eq_rows
#print axioms TorquatoStillinger.horizontal_bound
#print axioms TorquatoStillinger.vertical_oR
#print axioms TorquatoStillinger.hyperuniform_of_vertHyp
#print axioms TorquatoStillinger.periodic_hyperuniform
#print axioms TorquatoStillinger.thueMorse_hyperuniform
#print axioms TorquatoStillinger.hyperuniform_of_bounded_uniform
#print axioms TorquatoStillinger.qF_limit
#print axioms TorquatoStillinger.SF_bounded
#print axioms TorquatoStillinger.SF_uniform
#print axioms TorquatoStillinger.fibonacci_hyperuniform
#print axioms TorquatoStillinger.periodic_laminate_hyperuniform
#print axioms TorquatoStillinger.local_indistinguishability

-- Critical case |λ₂| = 1: period doubling
#print axioms TorquatoStillinger.bcnt_disc
#print axioms TorquatoStillinger.pd_gap_identity
#print axioms TorquatoStillinger.pd_gap_bound
#print axioms TorquatoStillinger.var_lower
#print axioms TorquatoStillinger.periodDoubling_not_hyperuniform

-- Exact variance orders
#print axioms TorquatoStillinger.var_upper
#print axioms TorquatoStillinger.nonPisot_variance_upper
#print axioms TorquatoStillinger.nonPisot_variance_order
#print axioms TorquatoStillinger.periodDoubling_variance_upper

-- Critical case, exact order R²
#print axioms TorquatoStillinger.riemann_mono
#print axioms TorquatoStillinger.level_sum_bound
#print axioms TorquatoStillinger.JJ_step
#print axioms TorquatoStillinger.EE_bound
#print axioms TorquatoStillinger.pd_main_bound
#print axioms TorquatoStillinger.pd_variance_lower_seq
#print axioms TorquatoStillinger.periodDoubling_variance_sharp
#print axioms TorquatoStillinger.periodDoubling_variance_order

-- Pisot side with rate R^{3/2}
#print axioms TorquatoStillinger.var_upper_eps
#print axioms TorquatoStillinger.vertical_rate
#print axioms TorquatoStillinger.var_rate_of_vertHypQ
#print axioms TorquatoStillinger.periodic_variance_rate
#print axioms TorquatoStillinger.thueMorse_variance_rate
#print axioms TorquatoStillinger.pre_bound
#print axioms TorquatoStillinger.SF_window_log
#print axioms TorquatoStillinger.vertical_rate_log
#print axioms TorquatoStillinger.var_rate_log
#print axioms TorquatoStillinger.fibonacci_variance_rate

-- Three dimensions: a Pisot laminate that is not hyperuniform
#print axioms TorquatoStillinger.mom_closed
#print axioms TorquatoStillinger.window_diff
#print axioms TorquatoStillinger.integral_G_eq_Hpw
#print axioms TorquatoStillinger.occurrence_window
#print axioms TorquatoStillinger.vert_box_lower
#print axioms TorquatoStillinger.plane_bound
#print axioms TorquatoStillinger.ballCount3_eq_planes
#print axioms TorquatoStillinger.boxVar3_lower
#print axioms TorquatoStillinger.lam3D_not_hyperuniform
#print axioms TorquatoStillinger.chiC_bound
#print axioms TorquatoStillinger.double_C_bound
#print axioms TorquatoStillinger.unfold1
#print axioms TorquatoStillinger.unfold2
#print axioms TorquatoStillinger.coeff_cK
#print axioms TorquatoStillinger.expand_basis
#print axioms TorquatoStillinger.parseval_cK
#print axioms TorquatoStillinger.FK_coeff
#print axioms TorquatoStillinger.ICdisk_sq_bound
#print axioms TorquatoStillinger.kendall_crystal
#print axioms TorquatoStillinger.ballCount_crystal
#print axioms TorquatoStillinger.crystal_boxVar
#print axioms TorquatoStillinger.sigma7_eq_lattice
#print axioms TorquatoStillinger.sigma7_latInj
#print axioms TorquatoStillinger.plane_kendall
#print axioms TorquatoStillinger.plane_bound_lin
#print axioms TorquatoStillinger.Q2.mom_closed
#print axioms TorquatoStillinger.Q2.window_diff
#print axioms TorquatoStillinger.Q2.occurrence_window
#print axioms TorquatoStillinger.Q2.window_pair
#print axioms TorquatoStillinger.Q2.vert_box_lower
#print axioms TorquatoStillinger.Q2.boxVar3_lower
#print axioms TorquatoStillinger.Q2.lam3D_not_hyperuniform
#print axioms TorquatoStillinger.large_sieve
#print axioms TorquatoStillinger.horiz_crystal
#print axioms TorquatoStillinger.ball3_ft_bound
#print axioms TorquatoStillinger.horiz3_torus
#print axioms TorquatoStillinger.TM3.lattice_G
#print axioms TorquatoStillinger.TM3.vert_TM
#print axioms TorquatoStillinger.TM3.H1
#print axioms TorquatoStillinger.TM3.H2
#print axioms TorquatoStillinger.TM3.boxVar3_TM_le
#print axioms TorquatoStillinger.TM3.lam3D_TM_hyperuniform
#print axioms TorquatoStillinger.Gen3.boxVar3_le
#print axioms TorquatoStillinger.Gen3.isHyperuniform3_of_vertical
#print axioms TorquatoStillinger.Gen3.lam3D_TM_hyperuniform'
#print axioms TorquatoStillinger.Gen3.vert_gen
#print axioms TorquatoStillinger.Gen3.fib3D_hyperuniform
#print axioms TorquatoStillinger.not_isGloballyStrictlyJammedStrong_of_isSaturated

-- Three dimensions: generic block-parameter laminate & 3D Σ7-twist FCC non-hyperuniformity (Thm. 5.4(3), App. B)
#print axioms TorquatoStillinger.Generic3D.len_mom_closed
#print axioms TorquatoStillinger.Generic3D.window_diff_generic_formula
#print axioms TorquatoStillinger.Generic3D.window_diff_generic
#print axioms TorquatoStillinger.Generic3D.C_lead_ne_zero
#print axioms TorquatoStillinger.Generic3D.DK_asymptotic
#print axioms TorquatoStillinger.Generic3D.integral_G_eq_Hpw
#print axioms TorquatoStillinger.Generic3D.occurrence_window_generic
#print axioms TorquatoStillinger.Generic3D.window_pair_generic
#print axioms TorquatoStillinger.Generic3D.vert_box_lower_generic
#print axioms TorquatoStillinger.Generic3D.shifted_crystal_bound_lin
#print axioms TorquatoStillinger.Generic3D.ballCount3_eq_planes
#print axioms TorquatoStillinger.Generic3D.inner_lower_generic
#print axioms TorquatoStillinger.Generic3D.boxVar3_lower_generic
#print axioms TorquatoStillinger.Generic3D.generic3D_not_hyperuniform
#print axioms TorquatoStillinger.Generic3D.sigma7CSL_latInj
#print axioms TorquatoStillinger.Generic3D.sigma7CSL_covolume
#print axioms TorquatoStillinger.Generic3D.sigma7Twist3D_not_hyperuniform
#print axioms TorquatoStillinger.Generic3D.sigma7Twist3D_csl_not_hyperuniform
