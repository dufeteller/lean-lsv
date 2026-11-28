import LSV

/- Inventory audit of representative statements; no novelty claim. -/

-- 1. Unbounded weighted products
#print axioms LSV.weighted_products_L1

-- 2. Entropy convergence by Vitali
#print axioms LSV.entropy_vitali_Lp
#print axioms LSV.growth_uniformIntegrable

-- 3. Entropy convergence on an infinite measure space
#print axioms LSV.global_entropy_L1

-- 4. Strong convergence of all density roots
#print axioms LSV.density_root_strong_convergence
#print axioms LSV.same_density_all_root_limits

-- 5. Weak chain rule for density roots
#print axioms LSV.weak_density_root_chain_closed
#print axioms LSV.weighted_dissipation_root_chain

-- 6. Weak derivatives vanish on the zero set
#print axioms LSV.weak_nonnegative_derivative_zero_set

-- 7. An integrable weak product rule
#print axioms LSV.weak_product_integrable

-- 8. Regularized inverses and weak quotients
#print axioms LSV.weak_shifted_inverse
#print axioms LSV.weak_quotient_positive_background

-- 9. Weak differentiation of a marginal
#print axioms LSV.weak_marginal_derivative

-- 10. Mollification and weak differentiation
#print axioms LSV.weak_derivative_mollify

-- 11. Variational identification of quadratic dissipation
#print axioms LSV.weak_dissipation_identification
#print axioms LSV.quadratic_bound_representation

-- 12. Representing Lp functionals on a finite-measure exhaustion
#print axioms LSV.lpFunctional_exists_power_density_on_cover

-- 13. A strong L1 Taylor remainder estimate
#print axioms LSV.planarTaylorTranslationRemainder_L1

-- 14. A BV representative of a distributional inequality
#print axioms LSV.distribution_entropy_global_BV

-- 15. Entropy entry for BV functions
#print axioms LSV.entropy_entry_from_energy_BV

-- 16. Endpoint traces of corrected BV entropies
#print axioms LSV.entropy_terminal_finite_trace
#print axioms LSV.corrected_entropy_extended_traces

-- 17. Strong compactness of the concrete Fourier densities
#print axioms LSV.SelectedFiniteDensitySequence.density_strong_subsequence
#print axioms LSV.SmoothPeriodicScalarCurve.exists_actual_density_strong_subsequence

-- 18. A continuous probability curve from moment functionals
#print axioms LSV.SelectedFiniteDensitySequence.torusMoment_riesz_probability
#print axioms LSV.SelectedFiniteDensitySequence.torusLaw_continuous

-- 19. Uniform entry for a Riccati differential inequality
#print axioms LSV.riccati_uniform_entry

-- 20. Transporting conditional expectations through equality in law
#print axioms LSV.conditionalExpectation_of_pair_law

-- 21. Positive and inverse moments of a normalized ratio
#print axioms LSV.probability_calibrated_ratio_moments

-- 22. Invariance under a multiplier of the conditioning variable
#print axioms LSV.conditional_variance_bounded_price_multiplier

-- 23. Strong convergence of the calibrated flux
#print axioms LSV.Calibration.flux_L1_tendsto

-- 24. Mixed-flux convergence with unbounded multipliers
#print axioms LSV.unbounded_mixed_flux_L1_tendsto

-- 25. A measurable positive completion of the conditional moment
#print axioms LSV.Calibration.completedConditionalMoment_measurable
#print axioms LSV.Calibration.completedConditionalMoment_calibration

-- 26. Strong existence for the scalar target diffusion
#print axioms LSV.OriginalLSVCoefficientValues.scalarSDE_exists_strong_solution

-- 27. Pathwise uniqueness for the scalar diffusion
#print axioms LSV.OriginalLSVCoefficientValues.scalarSDE_pathwise_unique_of_brownian

-- 28. Strong stability of the concrete scalar approximations
#print axioms LSV.OriginalLSVCoefficientValues.scalarApproximation_strong_L2_convergence

-- 29. Uniqueness of scalar probability-valued Fokker–Planck curves
#print axioms LSV.scalar_fokkerPlanck_probability_curve_unique

-- 30. Uniform moments of the scalar score
#print axioms LSV.SmoothPeriodicScalarCurve.score_all_moments_uniform

-- 31. A positive scalar density and Gaussian kernel representation
#print axioms LSV.OriginalLSVCoefficientValues.scalarEuler_exists_positive_gaussian_density

-- 32. Uniform Gaussian moments for the actual factor approximations
#print axioms LSV.OriginalLSVCoefficientValues.classical_actual_uniform_gaussian

-- 33. Uniform C3 Gaussian envelopes after time averaging
#print axioms LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve.normalizedEulerGaussianSource_uniform_derivative_envelope

-- 34. Uniqueness for singular Volterra inequalities
#print axioms LSV.volterra_zero_of_short_interval_mass
#print axioms LSV.volterra_half_power_zero

-- 35. Smoothing a drift while preserving its one-sided bound
#print axioms LSV.smoothedFactorDrift_uniform_one_sided
#print axioms LSV.smoothedFactorDrift_ae_tendsto

-- 36. Centred entropy dissipation on the torus
#print axioms LSV.TorusLSVData.centered_entropy_inequality
#print axioms LSV.TorusLSVData.centered_entropy_inequality_price_independent

-- 37. Time differentiation of conditional entropy
#print axioms LSV.SmoothEntropyCurve.entropy_derivative
#print axioms LSV.SmoothEntropyCurve.classical_entropy_inequality

-- 38. A positive nonlinear finite step with prescribed marginal
#print axioms LSV.PeriodicLSVCoefficients.finite_periodic_probability_step

-- 39. Periodic weak existence and a continuous law curve
#print axioms LSV.SmoothPeriodicScalarCurve.exists_periodic_probability_curve

-- 40. Doob's continuous-time L2 maximal inequality
#print axioms LSV.continuous_martingale_square_maximal
#print axioms LSV.continuous_martingale_maximal_probability

-- 41. Fourth moments from a bounded-speed quadratic clock
#print axioms LSV.OriginalLSVCoefficientValues.continuous_bounded_speed_clock_fourth_bound

-- 42. Lévy's Brownian characterization
#print axioms LSV.OriginalLSVCoefficientValues.finiteHorizonBrownian_of_continuous_unit_clock

-- 43. Gaussian independence from tested characteristic functions
#print axioms LSV.gaussian_independent_of_tested_characteristic

-- 44. Isometry of the constructed Itô integral
#print axioms LSV.OriginalLSVCoefficientValues.IsUniformGridItoIntegral.isometry

-- 45. Two Brownian drivers and inverse integral reconstruction
#print axioms LSV.OriginalLSVCoefficientValues.local_drivers_exists_global_brownian_reconstruction

-- 46. Continuous versions and relative filtration completion
#print axioms LSV.OriginalLSVCoefficientValues.local_martingale_exists_regular_continuous_version

-- 47. Continuous optional sampling with L1 control
#print axioms LSV.OriginalLSVCoefficientValues.continuous_martingale_stopped_condExp

-- 48. Common bounded localizers for two local martingales
#print axioms LSV.OriginalLSVCoefficientValues.continuous_local_martingale_pair_common_bounded_stops

-- 49. A martingale multiplied by an L1 primitive
#print axioms LSV.OriginalLSVCoefficientValues.martingalePrimitiveProduct_martingale

-- 50. From compact martingale tests to localized smooth tests
#print axioms LSV.OriginalLSVCoefficientValues.planar_smooth_generator_local_martingale_of_compact_tests

-- 51. Path-space tightness from fourth moments
#print axioms LSV.continuousPath_isTight_of_fourth_moment

-- 52. Tightness by uniform approximation in probability
#print axioms LSV.isTight_of_uniform_approximation_in_probability

-- 53. Nonnegative local martingales with constant expectations
#print axioms LSV.nonnegative_local_martingale_supermartingale
#print axioms LSV.nonnegative_local_martingale_of_constant_expectation

-- 54. Adding an integrable initial variable to a local martingale
#print axioms LSV.local_martingale_add_initial

-- 55. Brownian path laws and independence of the initial state
#print axioms LSV.FiniteHorizonBrownian.indep_initial_path
#print axioms LSV.FiniteHorizonBrownian.input_identDistrib
