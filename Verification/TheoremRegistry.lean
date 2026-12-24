/-
Declaration registry for the 49-page manuscript, ordered by Appendix A through E.
Registry of corresponding declarations, not a certificate of complete statement coverage.
The baseline uses general deterministic schedules `β : ℕ → ℝ`; individual hypotheses vary.
Known partial/scope cases before the additional declarations: B.1, C.1, C.2, D.3, D.6, E.7, E.9.
The additional B.1, C.1, C.2, D.3, E.7 and E.9 declarations below are active Lean code.
Their verification is required by the default build.
The original README.md and propositionmap.pdf are intentionally unchanged.
For manuscript notation use retProd β s T = ∏_{k=s}^{T-1} β_k,
weight β T 0 = retProd β 0 T, and
weight β T t = (1 - β (t-1)) * retProd β t T for 1 ≤ t ≤ T.
The squared weight mass excludes t = 0; the lag coefficient at time t+1
is ((1 - β t) / β t) * retProd β (t+1) T.
The original correspondence PDF has not yet been reconciled with these conventions.
-/
import EMA

/-! ## Appendix A -/

-- Lemma A.3 (lem:ema_expansion)
#check @EMA.ema_expansion
-- supporting identities
#check @EMA.ema_eq_weighted
#check @EMA.ema_online_eq
#check @EMA.lag_online_eq
#check @EMA.lag_online_restart
#check @EMA.lag_succ
#check @EMA.lag_online_succ
#check @EMA.tracking_inverse
#check @EMA.tracking_mutual_inverse

-- Property A.4 (prop:moving_quadratic_potential)
#check @EMA.moving_quadratic_potential
-- supporting identities
#check @EMA.ema_increment
#check @EMA.ema_increment_mem_span
#check @EMA.norm_ema_increment
#check @EMA.phi_shift
#check @EMA.gradient_phi_shift
#check @EMA.gradient_phi_ema_succ
#check @EMA.fixed_center_contraction
#check @EMA.potential_tracking
#check @EMA.ema_proximal_eq

-- Property A.5 (prop:optimizer_updates)
#check @EMA.optimizer_updates
#check @EMA.adam_coord_bound
#check @EMA.adam_norm_bound
#check @EMA.adam_sensitivity
#check @EMA.ofReal_adamConst
#check @EMA.ofReal_adamNormConst
#check @EMA.momentum_row
#check @EMA.sign_norm_le
#check @EMA.sign_not_lipschitz
#check @EMA.pol_of_svd
#check @EMA.pol_zero
#check @EMA.sum_sq_pol
#check @EMA.muon_norm_le
#check @EMA.muon_not_lipschitz
#check @EMA.optimizer_uniform_bounds
-- eq:optimizer_uniform_bound
#check @EMA.optimizer_uniform_bound
#check @EMA.optimizerEnvelope
#check @EMA.ofReal_optimizerEnvelope
-- measurability of the SGD/Momentum/Adam update maps (first sentence of ass:update_sensitivity)
#check @EMA.optimizer_maps_measurable
#check @EMA.continuous_adamUpdate
#check @EMA.momentum_eq
#check @EMA.mhat_eq
#check @EMA.mhat_sub_of_eq
#check @EMA.mhat_norm_le
#check @EMA.momentWeight_sum

/-! ## Appendix B -/

-- Lemma B.1 (thm:worst_case)
#check @EMA.worst_case
#check @EMA.lag_norm_le
#check @EMA.lag_norm_eq_of_const
#check @EMA.lag_domain_bound
#check @EMA.clippedPath
#check @EMA.lag_domain_attainment
-- supporting identities
#check @EMA.lag_norm_eq_iff
#check @EMA.memory_restart
#check @EMA.memory_age
#check @EMA.weight_partial_sum
#check @EMA.lag_tendsto_zero_iff
-- B.1: the zero-limit equivalence is stated; the quantitative limsup inequalities remain open.

-- Proposition B.2 (prop:potential_evolution)
#check @EMA.potential_evolution
#check @EMA.energy_dispersion
-- supporting identities
#check @EMA.potential_work
#check @EMA.energy_tracking
#check @EMA.energy_budget
#check @EMA.tracking_energy
#check @EMA.compression_potential

-- B.2, covariance and minimization from former Lemma E.5
#check @EMA.historical_covariance
#check @EMA.geometry_tracking
#check @EMA.quadratic_identity
#check @EMA.histPot_argmin_psd
#check @EMA.histPot_unbounded_below
#check @EMA.histPot_eq_min_add
#check @EMA.historical_recursion
#check @EMA.Qmin_recursion
#check @EMA.histPot_ema_closed_form
#check @EMA.histPot_online_sub_ema
-- supporting identities
#check @EMA.historical_center_shift
#check @EMA.geometry_recursion
#check @EMA.histPot_ema_eq_trace
#check @EMA.histPot_outer_min
#check @EMA.histPot_argmin_unique_iff
-- matrix form on ℝ^d
#check @EMA.historical_covariance_matrix
#check @EMA.quadratic_identity_matrix
#check @EMA.geometry_tracking_matrix
#check @EMA.histPotMat
#check @EMA.geometry_work

/-! ## Appendix C -/

-- Theorem C.1 (thm:geometry_energy)
#check @EMA.geometry_energy
-- matrix form on ℝ^d with Matrix.PosSemidef
#check @EMA.geometry_energy_matrix
#check @EMA.histCovMat
#check @EMA.updateEnergyMat
#check @EMA.histCovMat_eq
#check @EMA.updateEnergyMat_eq
#check @EMA.le_iff_posSemidef
#check @EMA.geometry_kernel_matrix
#check @EMA.kernelMat_posDef
-- supporting identities and lemmas
#check @EMA.geometry_pairwise
#check @EMA.geometry_terminal
#check @EMA.geometry_kernel
#check @EMA.inner_histCov_kernel
#check @EMA.kernel_quadratic
#check @EMA.kernel_posDef
#check @EMA.trace_histCov
#check @EMA.trace_updateEnergy
#check @EMA.geometry_energy_trace
#check @EMA.histMin_le_energy
#check @EMA.geometry_worst
#check @EMA.geometry_domain_trace
#check @EMA.two_histMin_pairwise
-- eq:history_geometric_factors (text before thm:explicit_history)
#check @EMA.kernel_trace
-- boundary cases
#check @EMA.geometry_T_one
#check @EMA.histCov_eq_zero_of_updateEnergy_eq_zero
-- additional pathwise covariance results
#check @EMA.dispersion_energy
#check @EMA.range_histCov
#check @EMA.histCov_tendsto_zero_iff
-- eigenvalue form via Courant–Fischer
#check @EMA.inner_apply_eq_sum_eigenvalues
#check @EMA.eigenvalues_le_of_inner_le
#check @EMA.eigenvalues_mono
#check @EMA.eigenvalues_sandwich
#check @EMA.geometry_eigenvalue_bounds

-- C.1: the recursive polynomial is defined; its determinant/root equivalence is not checked here.
#check @EMA.charPoly
#check @EMA.tridiagMat
#check @EMA.tridiagMat_mul_normKernelMat
#check @EMA.normKernelMat_mul_tridiagMat
-- C.1 proof, directional energy from former Lemma E.14
#check @EMA.chebS_pos
#check @EMA.chebS_cos_mul_sin
#check @EMA.chebS_neg

-- C.2, pathwise inputs
#check @EMA.histKernel_nonneg
#check @EMA.kernel_quadratic_vec
#check @EMA.kernel_form_nonneg
#check @EMA.kernel_minkowski
#check @EMA.ma_lag
#check @EMA.ma_lag_cancel
#check @EMA.ma_update_norm_le
#check @EMA.ma_histCov
#check @EMA.histMin_le_domain
#check @EMA.histMin_sq_le
#check @EMA.histMin_spectral_le

-- Theorem C.2 (thm:explicit_history), tracking fluctuations from former Lemma B.3
#check @EMA.tracking_fluctuations
-- almost-sure form (`u_t = A_t(s_t, g_t)` a.s.)
#check @EMA.tracking_fluctuations_ae
#check @EMA.tracking_sampling_bound_sharp_of_variance
#check @EMA.tracking_fluctuations_sharp_ae
-- eq:update_sampling_variance and supporting lemmas
#check @EMA.update_sampling_variance
#check @EMA.update_sampling_variance_ae
#check @EMA.condVar_ae_eq_condLaw
#check @EMA.variance_le_of_pairwise
#check @EMA.integral_prod_norm_sub_sq
#check @EMA.tracking_sampling_bound_of_variance
#check @EMA.tracking_fluctuation_bounded
#check @EMA.tracking_fluctuation_second
#check @EMA.integral_inner_fluct_eq_zero

-- C.2, scalar historical-moment bounds and minibatch specialization
#check @EMA.explicit_history
#check @EMA.history_constant
-- C.14 and C.23 in all directions (equivalent to matrix quadratic-form identity/order).
#check @EMA.integral_direction_add_centered
#check @EMA.inner_histCov_lag_step
#check @EMA.expected_histCov_conditional_direction
#check @EMA.expected_histCov_noise_lower
#check @EMA.expected_histCov_noise_eq_iff
-- supporting lemmas
#check @EMA.two_histMin_kernel
#check @EMA.expected_histMin_conditional
#check @EMA.explicit_history_lower
#check @EMA.kernel_minkowski_L2
#check @EMA.history_mean_noise_of_variance
#check @EMA.integral_norm_add_centered
#check @EMA.integral_update_variance_le
#check @EMA.minibatch_gradient_variance
#check @EMA.expected_histMin_le_domain
#check @EMA.expected_histMin_le_spectral

-- Lemma C.3 (thm:predictive_memory)
#check @EMA.predictive_memory
#check @EMA.predictive_memory_global
#check @EMA.predictive_memory_sharp
#check @EMA.predictive_memory_affine
#check @EMA.predictive_memory_local
#check @EMA.predictive_memory_local_sharp
-- coefficient form of both sharpness claims
#check @EMA.predictive_memory_coeff_optimal
#check @EMA.predictive_memory_local_coeff_optimal
-- supporting identities
#check @EMA.taylor_remainder_le
#check @EMA.weighted_taylor_le
#check @EMA.prediction_step_bound
-- prediction diversity and restart
#check @EMA.prediction_defect_restart
#check @EMA.weighted_minkowski
#check @EMA.abs_sqrt_weighted_sub_le
#check @EMA.weighted_var_eq
#check @EMA.prediction_diversity_geometry
#check @EMA.norm_sub_ema_le
#check @EMA.prediction_diversity_domain
#check @EMA.trace_comp_histCov_comp_adjoint
#check @EMA.affine_diversity_eq
#check @EMA.affine_diversity_kernel

/-! ## Appendix D -/

-- Theorem D.1 (thm:historical_learning)
#check @EMA.historical_learning_gap
#check @EMA.historical_learning_improves
#check @EMA.historical_learning_affine
#check @EMA.predictive_benefit
#check @EMA.comparison_firstOrder_of_strongConvex
-- supporting lemmas
#check @EMA.objLag_eq
#check @EMA.objective_gap
#check @EMA.prediction_gap
#check @EMA.prediction_gap_alg
#check @EMA.diversity_sandwich
#check @EMA.weighted_sandwich
#check @EMA.strongConvexOn_firstOrder
#check @EMA.firstOrder_of_strongConvex_smooth
#check @EMA.ComparisonConditions

-- Corollary D.2 (thm:explicit_objective_benefit)
#check @EMA.explicit_predictive_benefit
#check @EMA.expected_benefit_of_sandwich

-- Theorem D.3 (thm:correlated_predictive_benefit)
#check @EMA.correlated_predictive_benefit
#check @EMA.stationary_predictive_benefit
#check @EMA.stationary_expected_histMin
#check @EMA.stationary_histMin_tendsto
#check @EMA.stationary_histMin_tendsto_chiLim
-- D.33 general liminf/limsup bounds remain open.
-- supporting lemmas
#check @EMA.two_histMin_endpoint
#check @EMA.two_histMin_add
#check @EMA.expected_two_histMin_correlated
#check @EMA.online_telescope
#check @EMA.norm_sub_le_of_steps
#check @EMA.integral_comp_eq_of_map_eq
#check @EMA.aestronglyMeasurable_of_lipschitz_support
#check @EMA.histMin_const

-- Theorem D.4 (thm:potential_stability)
#check @EMA.potential_stability
#check @EMA.generalization_memory
-- supporting lemmas
#check @EMA.perturbation_potential
#check @EMA.perturbation_energy
#check @EMA.representation_defect_le
#check @EMA.hasGradientAt_psiPot
#check @EMA.weighted_cs
#check @EMA.fence_linear
#check @EMA.replace_terms_integrable
#check @EMA.replace_one_coupled
#check @EMA.integral_norm_le_sqrt

-- Theorem D.5 (thm:sample_propagation)
#check @EMA.sample_propagation
#check @EMA.temporal_stability
#check @EMA.temporal_stability_sharp
#check @EMA.temporal_generalization
#check @EMA.coordFiltration
#check @EMA.indep_coord_past
#check @EMA.responseOp_smul_id
-- supporting lemmas
#check @EMA.sample_rate
#check @EMA.responseKernel_eq_Ioc
#check @EMA.abs_gap_le_sum
#check @EMA.response_expansion
#check @EMA.ema_response_expansion
#check @EMA.norm_propg_le
#check @EMA.norm_responseOp_le
#check @EMA.integral_inner_op_mart
#check @EMA.memLp_response

-- Theorem D.6 (thm:dataset_memory)
-- Product law dataLaw P N uses the same marginal P for every coordinate.
#check @EMA.dataset_memory
#check @EMA.dataset_memory_order
#check @EMA.sign_example
#check @EMA.dataset_memory_upper_sharp
#check @EMA.dataset_memory_lower_sharp
#check @EMA.dataset_memory_order_sharp
#check @EMA.psiSingle_eq_jointPsi
-- supporting lemmas
#check @EMA.jointPsi_eq
#check @EMA.jointPsi_eq_integral
#check @EMA.varReduction_eq
#check @EMA.varReduction_eq_sum
#check @EMA.two_integral_histMin
#check @EMA.two_histMin_mean
#check @EMA.sum_interMass
#check @EMA.interMass_empty
#check @EMA.intOut_intOut
#check @EMA.integral_inner_intOut_comm
#check @EMA.memLp_intOut
#check @EMA.interaction_eq
#check @EMA.sum_interaction
#check @EMA.integral_inner_interaction
#check @EMA.integral_inner_intOut_self
#check @EMA.integral_inner_replace
#check @EMA.integral_norm_jointDiff
#check @EMA.interaction_eq_zero_of_dependsOn
#check @EMA.mobius_powerset
#check @EMA.sum_symmDiff_sign
#check @EMA.sum_sign_disjoint
#check @EMA.sum_choose_inversion
#check @EMA.alternating_partial_choose
#check @EMA.sum_order_inversion
#check @EMA.sum_truncated_inversion

-- Theorem D.7 (thm:independent_exposure_bound)
#check @EMA.exposure_expected_gap
#check @EMA.exposure_joint_bound
#check @EMA.explicit_minibatch_rate
-- Corollary 6 of Nguyen-Cung & Nguyen (2026)
#check @EMA.StabilityConcentration
#check @EMA.stabilityConcentration_holds
-- Theorem 1 of Nguyen-Cung & Nguyen (2026) and supporting lemmas
#check @EMA.stability_moment
#check @EMA.stability_tail
#check @EMA.bernstein_two_sided
#check @EMA.variational_decomposition
#check @EMA.distF_weak
#check @EMA.distF_le_sq
#check @EMA.lintegral_tOp_rpow_le
#check @EMA.sum_gamma_integral_rieszOp_le
#check @EMA.integral_mul_eq_sum_jointDiff
#check @EMA.abs_integral_sum_mul_le
#check @EMA.integral_abs_jointDiff_kSum_le
#check @EMA.sum_integral_rieszOp_sq_le
#check @EMA.exists_minimizer
-- parameterized forms (instantiated by `stabilityConcentration_holds`)
#check @EMA.exposure_joint_bound_of_concentration
#check @EMA.explicit_minibatch_rate_of_concentration
#check @EMA.exposure_balance
#check @EMA.minibatch_rate_le
#check @EMA.exposureVec_batch
-- supporting lemmas
#check @EMA.psgd_pair_recursion
#check @EMA.psgd_exposure
#check @EMA.sum_exposure
#check @EMA.batch_contraction
#check @EMA.norm_metricProj_sub_le
#check @EMA.metricProj_of_mem
#check @EMA.measurable_psgd

-- Corollary D.8 (thm:explicit_signed_gap)
#check @EMA.signed_gap_history
#check @EMA.signed_gap_final
#check @EMA.explicit_signed_gap_first
#check @EMA.psgd_condMean_le
#check @EMA.schedUniform_iid
-- supporting lemmas
#check @EMA.history_constant_of_variance
#check @EMA.integral_batch_dev_sq
#check @EMA.psgd_update_variance
#check @EMA.psgd_history_le
#check @EMA.schedFiltration
#check @EMA.SchedUniform
#check @EMA.psgdUpd
#check @EMA.empGrad
#check @EMA.integral_drawCount
#check @EMA.integral_drawCount_sq
#check @EMA.integral_sched_marginal
#check @EMA.integral_sched_pair
#check @EMA.integral_sq_weighted_counts
#check @EMA.psgd_pair_diff_le
#check @EMA.psgd_pair_second_moment
#check @EMA.weighted_pair_moment
#check @EMA.representation_defect_le_first
#check @EMA.gap_diff_le_of_pathwise
#check @EMA.abs_diff_weight_sum
#check @EMA.psgd_radius
#check @EMA.psgd_step_le
#check @EMA.psgd_sum_diff_le
#check @EMA.sqrt_contraction_lt_one

/-! ## Appendix E -/

-- Lemma E.1 (lem:weighted_covariance)
#check @EMA.weighted_covariance_matrix
#check @EMA.weighted_covariance
#check @EMA.weighted_parallel_axis
#check @EMA.weighted_pairwise

-- Lemma E.2 (lem:conditional_second_moments)
#check @EMA.conditional_second_moments
#check @EMA.conditional_quadratic_decomposition
#check @EMA.conditional_weighted_moment
-- supporting lemmas
#check @EMA.conditional_variance_identity
#check @EMA.condExp_inner_centered
#check @EMA.integral_inner_centered
#check @EMA.integrable_inner_of_memLp
#check @EMA.integral_inner_le_sqrt
#check @EMA.integral_norm_sum_sq_le

-- Lemma E.3 (lem:martingale_moments)
#check @EMA.martingale_moments
#check @EMA.martingale_isometry
#check @EMA.martingale_maximal_concentration
#check @EMA.martingale_isometry_of_martingale
#check @EMA.martingale_memLp
-- supporting pointwise inequalities
#check @EMA.cosh_sqrt_convex
#check @EMA.cosh_norm_add_le
#check @EMA.cosh_norm_ge_tangent

-- Lemma E.4 (lem:minibatch_moments)
#check @EMA.minibatch_moments_condLaw
#check @EMA.minibatch_moments
-- supporting lemmas
#check @EMA.minibatch_unbiased
#check @EMA.minibatch_variance_of_orthogonal
#check @EMA.minibatch_bounded
#check @EMA.minibatch_bounded_ae
#check @EMA.condExp_inner_of_condLaw_prod
#check @EMA.condExp_inner_of_condIndepFun
#check @EMA.condExp_inner_centered_of_condIndep
#check @EMA.condExp_inner_left_of_measurable
#check @EMA.integral_inner_prod
#check @EMA.condLaw
#check @EMA.condExp_ae_eq_integral_condLaw
#check @EMA.ae_integrable_condLaw

-- Lemma E.5 (lem:replace_one)
#check @EMA.replace_one
#check @EMA.swapCoord
#check @EMA.measurePreserving_swapCoord
#check @EMA.integral_comp_mp
#check @EMA.integrable_comp_mp

-- Lemma E.6 (lem:retained_scalar_response)
#check @EMA.retained_scalar_response
#check @EMA.scalar_response

-- Lemma E.7 (lem:temporal_correlation_kernel)
#check @EMA.ageMoment
#check @EMA.ageMoment_succ
#check @EMA.chiT_succ
#check @EMA.retProd_tendsto_zero_of_beta_tendsto
#check @EMA.chiT_tendsto_chiLim
#check @EMA.chi_kernels_tendsto_chiLim
-- Finite kernel identities; the explicit convergence (E.22) is stated above.
#check @EMA.chiLim
#check @EMA.chiLim_le_one
#check @EMA.chiT_lag_expansion
#check @EMA.chiT_le_one_sub_weight_zero_sq
#check @EMA.chiT_le_weightSqMass_mul
#check @EMA.chiStar_split
#check @EMA.chiStar_sub_chiT_tendsto_zero
#check @EMA.chiStar_tendsto_of_chiT_tendsto

-- Related correlation identities for D.3 and E.8

-- Lemma E.8 (thm:correlation_stability)
#check @EMA.retained_conditional_moment
#check @EMA.correlation_stability_bound
#check @EMA.retained_conditional_moment_sharp
#check @EMA.correlation_stability_sharp
-- supporting lemmas
#check @EMA.retained_conditional_moment_eq
#check @EMA.arCov_eq
#check @EMA.cov_arX
#check @EMA.integral_gLin_mul

-- Lemma E.9 (lem:response_mass)
#check @EMA.response_mass_tendsto_chiLim
#check @EMA.response_mass_sub_scaled_chiT_tendsto_zero
-- supporting identities and lemmas
#check @EMA.response_first_mass
#check @EMA.response_first_mass_mul
#check @EMA.response_first_mass_middle
#check @EMA.response_mass_finite
#check @EMA.response_mass_upper
#check @EMA.response_first_mass_tendsto
#check @EMA.response_mass_tendsto
-- Explicit convergent-schedule limit and vanishing remainder are stated; general limsup clause remains open.

-- Lemma E.10 (lem:bounded_differences)
#check @EMA.bounded_differences_dep
#check @EMA.bounded_differences
#check @EMA.bounded_differences_pi
-- supporting lemmas
#check @EMA.mgf_le_of_boundedDiff
#check @EMA.hasSubgaussianMGF_of_boundedDiff
#check @EMA.integral_pi_succ
#check @EMA.BoundedDiff.abs_sub_le

-- Lemma E.11 (thm:high_probability_memory)
#check @EMA.high_probability_memory
#check @EMA.genGap
#check @EMA.genGap_boundedDiff
#check @EMA.abs_integral_genGap_le
#check @EMA.measurable_genGap

-- Lemma E.12 (thm:exposure_concentration)
#check @EMA.exposure_concentration
#check @EMA.exposure_concentration_pi
-- supporting lemmas
#check @EMA.exposure_second_moment
#check @EMA.expoDev_boundedDiff

-- Lemma E.13 (lem:reshuffle_memory)
#check @EMA.reshuffle_memory
#check @EMA.reshuffle_memory_pi
-- supporting lemmas
#check @EMA.reshuffle_second_moment
#check @EMA.epochVar_le
#check @EMA.reshuffleDev_boundedDiff
#check @EMA.integral_unifPerm_apply
#check @EMA.sum_perm_apply


/-! ## General time-varying schedule (`β : ℕ → ℝ`) core & kernel declarations -/
#check @EMA.retProd
#check @EMA.retProd_step
#check @EMA.retProd_le_one
#check @EMA.retProd_telescope
#check @EMA.weight
#check @EMA.weight_sum
#check @EMA.weight_pos
#check @EMA.meanAge
#check @EMA.weightSqMass
#check @EMA.weightSqMass_nonneg
#check @EMA.ema
#check @EMA.lag
#check @EMA.ema_add
#check @EMA.ema_mem_of_convex
#check @EMA.weight_sum_lt
#check @EMA.lag_eq_weighted_diff
#check @EMA.lag_sharp
#check @EMA.varrho
#check @EMA.varrho_succ_eq
#check @EMA.lowerFactor
#check @EMA.lowerFactorMat
#check @EMA.normKernel
#check @EMA.normKernelMat
#check @EMA.normKernelMat_gram
#check @EMA.normKernelLin
#check @EMA.specUpper
#check @EMA.specLower
#check @EMA.specUpper_T_one
#check @EMA.specLower_T_one
#check @EMA.geometry_spectral_bounds
#check @EMA.geometry_spectral_optimal
#check @EMA.kernel_entry_sum
#check @EMA.geometry_aligned_bound
#check @EMA.responseKernel
#check @EMA.responseKernel_nonneg
#check @EMA.responseKernel_partial_le
#check @EMA.rhoT
#check @EMA.rhoT_nonneg
#check @EMA.rhoT_le_one
#check @EMA.rhoT_tendsto_zero
#check @EMA.chiT
#check @EMA.chiT_nonneg
#check @EMA.chiStar
#check @EMA.response_second_mass_mul
#check @EMA.response_mass_weight_sq
#check @EMA.response_mass_horizon

-- Additional characteristic determinant, equality and asymptotic results.
#check @EMA.tridiagEntry
#check @EMA.tridiagMat_apply
#check @EMA.charPoly_eq_det
#check @EMA.charPoly_zero_iff
#check @EMA.charPoly_inv_eigenvalue
#check @EMA.charPoly_root_bounds
#check @EMA.charPoly_extreme_roots
#check @EMA.normKernelLin_rayleigh_eq
#check @EMA.geometry_directional_eq
#check @EMA.lag_limsup_bounds
#check @EMA.limsup_affine_vanishing_error
#check @EMA.chiT_le_one
#check @EMA.chiStar_limsup_eq_chiT
#check @EMA.response_mass_limsup
#check @EMA.stationary_benefit_limsup_bounds
