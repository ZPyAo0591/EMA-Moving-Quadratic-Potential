/-
Axiom audit for the main declarations across the formalization.
Expected axioms: `propext`, `Classical.choice`, `Quot.sound`.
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
#print axioms EMA.pol_zero
#print axioms EMA.pol_of_svd
#print axioms EMA.sum_sq_pol
#print axioms EMA.optimizer_uniform_bounds
#print axioms EMA.optimizer_uniform_bound
#print axioms EMA.ofReal_optimizerEnvelope
#print axioms EMA.optimizer_maps_measurable
-- thm:worst_case
#print axioms EMA.worst_case
#print axioms EMA.lag_norm_eq_iff
-- thm:worst_case (asymptotic and sharpness remarks)
-- prop:potential_evolution
#print axioms EMA.potential_evolution
-- Proposition B.2, historical covariance from former Lemma E.5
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
-- Theorem C.1 proof, directional energy from former Lemma E.14
-- thm:geometry_energy
#print axioms EMA.geometry_energy
#print axioms EMA.geometry_energy_matrix
#print axioms EMA.le_iff_posSemidef
#print axioms EMA.histCovMat_eq
#print axioms EMA.updateEnergyMat_eq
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
#print axioms EMA.geometry_domain_trace
#print axioms EMA.geometry_work
#print axioms EMA.dispersion_energy
#print axioms EMA.range_histCov
#print axioms EMA.histCov_tendsto_zero_iff
-- eigenvalue (Courant–Fischer) corollary
#print axioms EMA.eigenvalues_le_of_inner_le
#print axioms EMA.eigenvalues_mono
#print axioms EMA.geometry_eigenvalue_bounds
-- thm:predictive_memory
#print axioms EMA.predictive_memory
#print axioms EMA.predictive_memory_coeff_optimal
#print axioms EMA.predictive_memory_local_coeff_optimal
#print axioms EMA.taylor_remainder_le
-- thm:predictive_memory (prediction diversity and restart)
#print axioms EMA.prediction_defect_restart
#print axioms EMA.prediction_diversity_geometry
#print axioms EMA.prediction_diversity_domain
#print axioms EMA.trace_comp_histCov_comp_adjoint
#print axioms EMA.affine_diversity_eq
#print axioms EMA.affine_diversity_kernel
-- thm:explicit_history (pathwise inputs)
#print axioms EMA.kernel_quadratic_vec
#print axioms EMA.kernel_form_nonneg
#print axioms EMA.kernel_minkowski
#print axioms EMA.histKernel_nonneg
#print axioms EMA.ma_lag
#print axioms EMA.ma_lag_cancel
#print axioms EMA.ma_update_norm_le
#print axioms EMA.ma_histCov
#print axioms EMA.histMin_le_domain
#print axioms EMA.histMin_sq_le
#print axioms EMA.histMin_spectral_le
-- thm:explicit_history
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
-- lem:response_mass
#print axioms EMA.response_first_mass
#print axioms EMA.response_first_mass_middle
#print axioms EMA.response_mass_finite
#print axioms EMA.response_mass_upper
-- deterministic kernel identities for thm:correlation_stability / eq:stationary_history_factor
-- Appendix E (stochastic lemmas)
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
-- Theorem C.2, tracking fluctuations from former Lemma B.3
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
-- thm:historical_learning
#print axioms EMA.historical_learning_gap
#print axioms EMA.historical_learning_improves
#print axioms EMA.historical_learning_affine
#print axioms EMA.predictive_benefit
-- Corollary D.2
#print axioms EMA.explicit_predictive_benefit
-- Further Theorem D.1 lemmas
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
-- Theorem D.7 (thm:independent_exposure_bound)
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
-- Corollary D.8 (thm:explicit_signed_gap)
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
-- almost-sure variants
#print axioms EMA.tracking_fluctuations_ae
#print axioms EMA.update_sampling_variance_ae
#print axioms EMA.minibatch_bounded_ae
#print axioms EMA.integral_update_variance_le


/-! ## General time-varying schedule (`β : ℕ → ℝ`) core & kernel declarations -/
#print axioms EMA.retProd
#print axioms EMA.retProd_step
#print axioms EMA.retProd_le_one
#print axioms EMA.retProd_telescope
#print axioms EMA.weight
#print axioms EMA.weight_sum
#print axioms EMA.weight_pos
#print axioms EMA.meanAge
#print axioms EMA.weightSqMass
#print axioms EMA.weightSqMass_nonneg
#print axioms EMA.ema
#print axioms EMA.lag
#print axioms EMA.ema_add
#print axioms EMA.ema_mem_of_convex
#print axioms EMA.weight_sum_lt
#print axioms EMA.lag_eq_weighted_diff
#print axioms EMA.lag_sharp
#print axioms EMA.varrho
#print axioms EMA.varrho_succ_eq
#print axioms EMA.lowerFactor
#print axioms EMA.lowerFactorMat
#print axioms EMA.normKernel
#print axioms EMA.normKernelMat
#print axioms EMA.normKernelMat_gram
#print axioms EMA.normKernelLin
#print axioms EMA.specUpper
#print axioms EMA.specLower
#print axioms EMA.specUpper_T_one
#print axioms EMA.specLower_T_one
#print axioms EMA.geometry_spectral_bounds
#print axioms EMA.geometry_spectral_optimal
#print axioms EMA.kernel_entry_sum
#print axioms EMA.geometry_aligned_bound
#print axioms EMA.responseKernel
#print axioms EMA.responseKernel_nonneg
#print axioms EMA.responseKernel_partial_le
#print axioms EMA.rhoT
#print axioms EMA.rhoT_nonneg
#print axioms EMA.rhoT_le_one
#print axioms EMA.rhoT_tendsto_zero
#print axioms EMA.chiT
#print axioms EMA.chiT_nonneg
#print axioms EMA.chiT_le_one_sub_weight_zero_sq
#print axioms EMA.chiT_le_weightSqMass_mul
#print axioms EMA.chiStar
#print axioms EMA.chiStar_split
#print axioms EMA.chiStar_tendsto_of_chiT_tendsto
#print axioms EMA.chiT_lag_expansion
#print axioms EMA.response_second_mass_mul
#print axioms EMA.response_mass_weight_sq
#print axioms EMA.response_mass_horizon
#print axioms EMA.response_first_mass_tendsto
#print axioms EMA.response_mass_tendsto

-- Additional baseline declarations highlighted by the corrected scope map.
#print axioms EMA.charPoly
#print axioms EMA.tridiagMat_mul_normKernelMat
#print axioms EMA.normKernelMat_mul_tridiagMat
#print axioms EMA.chiLim
#print axioms EMA.chiLim_le_one
#print axioms EMA.chiStar_sub_chiT_tendsto_zero

-- Additional B.1, C.2, E.7 and E.9 results.
#print axioms EMA.clippedPath
#print axioms EMA.lag_domain_attainment
#print axioms EMA.ageMoment
#print axioms EMA.ageMoment_succ
#print axioms EMA.chiT_succ
#print axioms EMA.retProd_tendsto_zero_of_beta_tendsto
#print axioms EMA.chiT_tendsto_chiLim
#print axioms EMA.chi_kernels_tendsto_chiLim
#print axioms EMA.response_mass_tendsto_chiLim
#print axioms EMA.response_mass_sub_scaled_chiT_tendsto_zero
#print axioms EMA.tracking_sampling_bound_sharp_of_variance
#print axioms EMA.tracking_fluctuations_sharp_ae

-- Additional B.1, C.2 and D.3 results.
#print axioms EMA.lag_tendsto_zero_iff
#print axioms EMA.integral_direction_add_centered
#print axioms EMA.inner_histCov_lag_step
#print axioms EMA.expected_histCov_conditional_direction
#print axioms EMA.expected_histCov_noise_lower
#print axioms EMA.expected_histCov_noise_eq_iff
#print axioms EMA.stationary_expected_histMin
#print axioms EMA.stationary_histMin_tendsto
#print axioms EMA.stationary_histMin_tendsto_chiLim

-- Additional characteristic determinant, equality and asymptotic results.
#print axioms EMA.tridiagEntry
#print axioms EMA.tridiagMat_apply
#print axioms EMA.charPoly_eq_det
#print axioms EMA.charPoly_zero_iff
#print axioms EMA.charPoly_inv_eigenvalue
#print axioms EMA.charPoly_root_bounds
#print axioms EMA.charPoly_extreme_roots
#print axioms EMA.normKernelLin_rayleigh_eq
#print axioms EMA.geometry_directional_eq
#print axioms EMA.lag_limsup_bounds
#print axioms EMA.limsup_affine_vanishing_error
#print axioms EMA.chiT_le_one
#print axioms EMA.chiStar_limsup_eq_chiT
#print axioms EMA.response_mass_limsup
#print axioms EMA.stationary_benefit_limsup_bounds
