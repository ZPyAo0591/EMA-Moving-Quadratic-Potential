/-
Kernel axiom audit for every declaration mapped to a source result in the registry.
Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.
The outer workflow script performs an independent audit; this file keeps a local record
that is re-run by `lake build +Main`.
-/
import EMA

-- lem:ema_expansion
#print axioms EMA.ema_expansion
#print axioms EMA.tracking_mutual_inverse
-- prop:moving_quadratic_potential
#print axioms EMA.moving_quadratic_potential
-- prop:optimizer_updates
#print axioms EMA.optimizer_updates
#print axioms EMA.ofReal_adamConst
#print axioms EMA.ofReal_adamNormConst
#print axioms EMA.pol_of_svd
#print axioms EMA.sum_sq_pol
#print axioms EMA.optimizer_uniform_bounds
#print axioms EMA.optimizer_uniform_bound
#print axioms EMA.ofReal_optimizerEnvelope
#print axioms EMA.optimizer_maps_measurable
-- thm:worst_case
#print axioms EMA.worst_case
#print axioms EMA.lag_norm_eq_iff
-- Phase 03 round 4: remaining remarks in the proof of thm:worst_case
#print axioms EMA.half_life
#print axioms EMA.retained_weight
#print axioms EMA.lag_limsup_le
#print axioms EMA.update_limsup_le
#print axioms EMA.lag_limsup_const
#print axioms EMA.update_limsup_alternating
#print axioms EMA.lag_tendsto_zero_iff
#print axioms EMA.domain_bound_sharp
-- prop:potential_evolution
#print axioms EMA.potential_evolution
-- lem:historical_covariance
#print axioms EMA.historical_covariance
#print axioms EMA.histPot_eq_min_add
#print axioms EMA.Qmin_recursion
#print axioms EMA.histPot_ema_closed_form
#print axioms EMA.histPot_online_sub_ema
#print axioms EMA.historical_recursion
#print axioms EMA.histPot_outer_min
#print axioms EMA.histPot_argmin_unique_iff
#print axioms EMA.historical_covariance_matrix
#print axioms EMA.quadratic_identity_matrix
-- lem:directional_energy
#print axioms EMA.directional_energy
-- thm:geometry_energy
#print axioms EMA.geometry_energy
#print axioms EMA.geometry_energy_matrix
#print axioms EMA.le_iff_posSemidef
#print axioms EMA.histCovMat_eq
#print axioms EMA.updateEnergyMat_eq
#print axioms EMA.directional_identity
#print axioms EMA.geometry_kernel_matrix
#print axioms EMA.kernelMat_posDef
#print axioms EMA.geometry_tracking_matrix
#print axioms EMA.geometry_kernel
#print axioms EMA.kernel_posDef
#print axioms EMA.geometry_terminal
#print axioms EMA.geometry_energy_trace
#print axioms EMA.histMin_le_energy
#print axioms EMA.geometry_T_one
#print axioms EMA.histCov_eq_zero_of_updateEnergy_eq_zero
#print axioms EMA.geometry_constant_exact_bound
#print axioms EMA.constant_tracking_le
#print axioms EMA.geometry_domain_trace
#print axioms EMA.kernel_sum_eq
#print axioms EMA.kernel_trace_eq
#print axioms EMA.geometry_work
#print axioms EMA.dispersion_energy
#print axioms EMA.range_histCov
#print axioms EMA.histCov_tendsto_zero_iff
#print axioms EMA.geometry_constant_exact_attained
-- Phase 03 round 3: eigenvalue (Courant–Fischer) corollary
#print axioms EMA.eigenvalues_le_of_inner_le
#print axioms EMA.eigenvalues_mono
#print axioms EMA.geometry_eigenvalue_bounds
#print axioms EMA.geometry_spectral_eigenvalues
-- thm:predictive_memory
#print axioms EMA.predictive_memory
#print axioms EMA.predictive_memory_coeff_optimal
#print axioms EMA.predictive_memory_local_coeff_optimal
#print axioms EMA.taylor_remainder_le
-- Phase 03 round 3: proof-internal claims of thm:predictive_memory
#print axioms EMA.prediction_defect_restart
#print axioms EMA.prediction_diversity_geometry
#print axioms EMA.prediction_diversity_domain
#print axioms EMA.trace_comp_histCov_comp_adjoint
#print axioms EMA.affine_diversity_eq
#print axioms EMA.affine_diversity_kernel
#print axioms EMA.prediction_constant_step
-- Phase 03 round 3: deterministic inputs of thm:explicit_history (pending, phase 4)
#print axioms EMA.kernel_quadratic_vec
#print axioms EMA.kernel_form_nonneg
#print axioms EMA.kernel_minkowski
#print axioms EMA.histKernel_nonneg
#print axioms EMA.centered_profile_eq
#print axioms EMA.centered_profile_tendsto
#print axioms EMA.ma_lag
#print axioms EMA.ma_lag_cancel
#print axioms EMA.ma_update_norm_le
#print axioms EMA.ma_histCov
#print axioms EMA.ma_weight_sum
#print axioms EMA.histMin_le_domain
#print axioms EMA.histMin_sq_le
#print axioms EMA.histMin_spectral_le
-- thm:explicit_history (Phase 04 round 2)
#print axioms EMA.explicit_history
#print axioms EMA.history_constant
#print axioms EMA.expected_histMin_conditional
#print axioms EMA.kernel_minkowski_L2
#print axioms EMA.history_mean_noise_of_variance
-- lem:weighted_covariance
#print axioms EMA.weighted_covariance
#print axioms EMA.weighted_covariance_matrix
-- lem:retained_scalar_response
#print axioms EMA.retained_scalar_response
#print axioms EMA.scalar_response
-- lem:temporal_correlation_kernel
#print axioms EMA.temporal_correlation_kernel
#print axioms EMA.chiT_closed_form
#print axioms EMA.chiT_tendsto
#print axioms EMA.chiT_separated_diagonal
#print axioms EMA.chiT_eq_sum_square
#print axioms EMA.chi_double_hasSum
#print axioms EMA.chi_double_series
-- lem:response_mass
#print axioms EMA.response_mass
#print axioms EMA.response_mass_tsum
#print axioms EMA.response_first_mass
#print axioms EMA.response_first_mass_middle
#print axioms EMA.response_mass_finite
#print axioms EMA.response_mass_finite_self
#print axioms EMA.response_mass_upper
#print axioms EMA.finite_response_comparison
#print axioms EMA.responseKernel_eq_of_ne
#print axioms EMA.responseKernel_self
#print axioms EMA.rhoT_eq_of_ne
#print axioms EMA.rhoT_self
-- deterministic kernel identities for thm:correlation_stability / eq:stationary_history_factor
#print axioms EMA.weighted_chiT
#print axioms EMA.chiStar_eq
#print axioms EMA.chiStar_tendsto
-- Phase 04
-- lem:conditional_second_moments
#print axioms EMA.conditional_second_moments
#print axioms EMA.conditional_quadratic_decomposition
#print axioms EMA.conditional_weighted_moment
#print axioms EMA.conditional_variance_identity
-- thm:correlation_stability
#print axioms EMA.retained_conditional_moment
#print axioms EMA.correlation_stability_bound
#print axioms EMA.retained_conditional_moment_sharp
#print axioms EMA.correlation_stability_sharp
-- lem:martingale_moments
#print axioms EMA.martingale_moments
#print axioms EMA.martingale_maximal_concentration
#print axioms EMA.cosh_norm_add_le
#print axioms EMA.martingale_isometry
#print axioms EMA.martingale_isometry_of_martingale
-- lem:minibatch_moments
#print axioms EMA.minibatch_moments_condLaw
#print axioms EMA.minibatch_moments
#print axioms EMA.minibatch_unbiased
#print axioms EMA.minibatch_variance_of_orthogonal
#print axioms EMA.minibatch_bounded
#print axioms EMA.condExp_inner_of_condLaw_prod
#print axioms EMA.condExp_inner_of_condIndepFun
-- prop:tracking_fluctuations
#print axioms EMA.tracking_fluctuations
#print axioms EMA.update_sampling_variance
#print axioms EMA.tracking_sampling_bound_of_variance
#print axioms EMA.tracking_fluctuation_bounded
#print axioms EMA.tracking_fluctuation_second
-- lem:replace_one
#print axioms EMA.replace_one
#print axioms EMA.measurePreserving_swapCoord
-- thm:high_probability_memory
#print axioms EMA.high_probability_memory
#print axioms EMA.genGap_boundedDiff
#print axioms EMA.abs_integral_genGap_le
-- lem:reshuffle_memory
#print axioms EMA.reshuffle_memory
#print axioms EMA.reshuffle_memory_pi
#print axioms EMA.reshuffle_second_moment
#print axioms EMA.reshuffleDev_boundedDiff
-- lem:bounded_differences
#print axioms EMA.bounded_differences_dep
#print axioms EMA.bounded_differences
#print axioms EMA.bounded_differences_pi
#print axioms EMA.mgf_le_of_boundedDiff
-- thm:exposure_concentration
#print axioms EMA.exposure_concentration
#print axioms EMA.exposure_concentration_pi
#print axioms EMA.exposure_second_moment
-- Phase 05: thm:historical_learning
#print axioms EMA.historical_learning_gap
#print axioms EMA.historical_learning_improves
#print axioms EMA.historical_learning_affine
#print axioms EMA.predictive_benefit
#print axioms EMA.explicit_predictive_benefit
#print axioms EMA.comparison_firstOrder_of_strongConvex
#print axioms EMA.diversity_sandwich
#print axioms EMA.objLag_eq
#print axioms EMA.prediction_gap
-- thm:correlated_predictive_benefit
#print axioms EMA.correlated_predictive_benefit
#print axioms EMA.stationary_predictive_benefit
#print axioms EMA.expected_two_histMin_correlated
#print axioms EMA.two_histMin_endpoint
-- thm:potential_stability
#print axioms EMA.potential_stability
#print axioms EMA.generalization_memory
#print axioms EMA.perturbation_potential
#print axioms EMA.perturbation_energy
#print axioms EMA.representation_defect_le
-- thm:sample_propagation
#print axioms EMA.sample_propagation
#print axioms EMA.temporal_stability
#print axioms EMA.temporal_stability_sharp
#print axioms EMA.temporal_generalization
#print axioms EMA.sample_rate
-- thm:dataset_memory
#print axioms EMA.dataset_memory
#print axioms EMA.dataset_memory_order
#print axioms EMA.sign_example
#print axioms EMA.dataset_memory_upper_sharp
#print axioms EMA.dataset_memory_lower_sharp
#print axioms EMA.dataset_memory_order_sharp
#print axioms EMA.psiSingle_eq_jointPsi
#print axioms EMA.jointPsi_eq
#print axioms EMA.integral_norm_jointDiff
-- thm:independent_exposure_bound (proved, Phase 05 round 5)
#print axioms EMA.exposure_expected_gap
#print axioms EMA.exposure_joint_bound
#print axioms EMA.explicit_minibatch_rate
#print axioms EMA.stabilityConcentration_holds
#print axioms EMA.stability_moment
#print axioms EMA.stability_tail
#print axioms EMA.bernstein_two_sided
#print axioms EMA.variational_decomposition
#print axioms EMA.psgd_pair_recursion
#print axioms EMA.psgd_exposure
#print axioms EMA.exposure_joint_bound_of_concentration
#print axioms EMA.explicit_minibatch_rate_of_concentration
#print axioms EMA.exposure_balance
#print axioms EMA.minibatch_rate_le
-- thm:explicit_signed_gap (proved, Phase 05 round 3)
#print axioms EMA.signed_gap_history
#print axioms EMA.signed_gap_final
#print axioms EMA.psgd_condMean_le
#print axioms EMA.schedUniform_iid
#print axioms EMA.psgd_update_variance
#print axioms EMA.psgd_pair_second_moment
#print axioms EMA.history_constant_of_variance
#print axioms EMA.explicit_signed_gap_first
#print axioms EMA.representation_defect_le_first
#print axioms EMA.abs_diff_weight_sum
#print axioms EMA.psgd_radius
-- Phase 06 (global audit): almost-sure forms required by the paper's a.s. convention
#print axioms EMA.tracking_fluctuations_ae
#print axioms EMA.tracking_fluctuations
#print axioms EMA.update_sampling_variance_ae
#print axioms EMA.update_sampling_variance
#print axioms EMA.minibatch_bounded_ae
#print axioms EMA.minibatch_bounded
#print axioms EMA.integral_update_variance_le
