/-
Declaration registry for the 48-page manuscript, ordered by Appendix A through E.
See propositionmap.pdf for the correspondence and the scope of the C.2 statements.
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
#check @EMA.sum_lag_eq
#check @EMA.ema_second_order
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
-- supporting identities
#check @EMA.lag_norm_eq_iff
#check @EMA.memory_restart
#check @EMA.memory_age
#check @EMA.memory_size
#check @EMA.weight_partial_sum
#check @EMA.lag_const_closed_form
-- asymptotic and sharpness remarks
#check @EMA.half_life
#check @EMA.retained_weight
#check @EMA.lag_limsup_le
#check @EMA.update_limsup_le
#check @EMA.lag_limsup_const
#check @EMA.update_limsup_alternating
#check @EMA.lag_tendsto_zero_iff
#check @EMA.domain_bound_sharp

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
#check @EMA.spectral_root_existsUnique
#check @EMA.spectral_root'_existsUnique
#check @EMA.geometry_spectral_upper
#check @EMA.geometry_spectral_lower
#check @EMA.spectral_attained
#check @EMA.spectral_upper_optimal
#check @EMA.spectral_lower_optimal
#check @EMA.geometry_energy_bounds
#check @EMA.geometry_energy_bounds_optimal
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
#check @EMA.geometry_constant_exact_bound
#check @EMA.constant_tracking_le
#check @EMA.geometry_domain_trace
#check @EMA.two_histMin_pairwise
#check @EMA.weight_sq_sum
-- eq:history_geometric_factors (text before thm:explicit_history)
#check @EMA.kernel_sum
#check @EMA.kernel_sum_eq
#check @EMA.kernel_trace
#check @EMA.kernel_trace_eq
#check @EMA.dispersion_profile
-- boundary cases
#check @EMA.geometry_T_one
#check @EMA.histCov_eq_zero_of_updateEnergy_eq_zero
#check @EMA.spectral_root_T_one
#check @EMA.spectral_root'_T_one
#check @EMA.spectral_roots_distinct
-- additional pathwise covariance results
#check @EMA.dispersion_energy
#check @EMA.range_histCov
#check @EMA.histCov_tendsto_zero_iff
#check @EMA.geometry_constant_exact_attained
-- eigenvalue form via Courant–Fischer
#check @EMA.inner_apply_eq_sum_eigenvalues
#check @EMA.eigenvalues_le_of_inner_le
#check @EMA.eigenvalues_mono
#check @EMA.eigenvalues_sandwich
#check @EMA.geometry_eigenvalue_bounds
#check @EMA.geometry_spectral_eigenvalues

-- C.1 proof, directional energy from former Lemma E.14
#check @EMA.directional_energy
#check @EMA.directional_identity
#check @EMA.sos_identity
#check @EMA.chebS_pos
#check @EMA.chebS_cos_mul_sin
#check @EMA.chebS_neg

-- C.2, pathwise inputs
#check @EMA.histKernel_nonneg
#check @EMA.kernel_quadratic_vec
#check @EMA.kernel_form_eq_weighted
#check @EMA.kernel_form_nonneg
#check @EMA.kernel_minkowski
#check @EMA.centered_profile_reindex
#check @EMA.centered_profile_eq
#check @EMA.centered_profile_tendsto
#check @EMA.ma_lag
#check @EMA.ma_lag_cancel
#check @EMA.ma_update_norm_le
#check @EMA.ma_histCov
#check @EMA.ma_weight_sum
#check @EMA.histMin_le_domain
#check @EMA.histMin_sq_le
#check @EMA.histMin_spectral_le

-- Theorem C.2 (thm:explicit_history), tracking fluctuations from former Lemma B.3
#check @EMA.tracking_fluctuations
-- almost-sure form (`u_t = A_t(s_t, g_t)` a.s.)
#check @EMA.tracking_fluctuations_ae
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
-- The conditional covariance identity and lower bound here are in trace form.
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
#check @EMA.prediction_constant_step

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
#check @EMA.temporal_correlation_kernel
#check @EMA.chiT_closed_form
#check @EMA.chiT_tendsto
#check @EMA.chiT_separated_diagonal
-- double-series representation
#check @EMA.chiT_eq_sum_square
#check @EMA.chi_double_hasSum
#check @EMA.chi_double_series

-- Related correlation identities for D.3 and E.8
#check @EMA.weighted_chiT
#check @EMA.chiStar_eq
#check @EMA.chiStar_tendsto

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
#check @EMA.response_mass
#check @EMA.response_mass_tsum
-- supporting identities and lemmas
#check @EMA.responseKernel_succ
#check @EMA.responseKernel_eq_of_ne
#check @EMA.responseKernel_self
#check @EMA.response_first_mass
#check @EMA.response_first_mass_mul
#check @EMA.response_first_mass_middle
#check @EMA.rhoT_eq_of_ne
#check @EMA.rhoT_self
#check @EMA.response_mass_finite
#check @EMA.response_mass_finite_self
#check @EMA.finite_response_comparison
#check @EMA.response_mass_upper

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
