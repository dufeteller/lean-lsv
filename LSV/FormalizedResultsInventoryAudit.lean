import LSV

/- Inventory audit of representative statements; no novelty claim. -/

-- 1. Produits pondérés non bornés
#print axioms LSV.weighted_products_L1

-- 2. Convergence des entropies par Vitali
#print axioms LSV.entropy_vitali_Lp
#print axioms LSV.growth_uniformIntegrable

-- 3. Entropies sur un espace de mesure infinie
#print axioms LSV.global_entropy_L1

-- 4. Convergence forte de toutes les racines
#print axioms LSV.density_root_strong_convergence
#print axioms LSV.same_density_all_root_limits

-- 5. Règle de chaîne faible pour les racines
#print axioms LSV.weak_density_root_chain_closed
#print axioms LSV.weighted_dissipation_root_chain

-- 6. Annulation du gradient sur le zéro d'une densité
#print axioms LSV.weak_nonnegative_derivative_zero_set

-- 7. Produit et quotient en dérivées faibles
#print axioms LSV.weak_product_integrable

-- 8. Inverse régularisé et quotient faible
#print axioms LSV.weak_shifted_inverse
#print axioms LSV.weak_quotient_positive_background

-- 9. Différentiation faible d'une marginale
#print axioms LSV.weak_marginal_derivative

-- 10. Convolution et dérivée faible
#print axioms LSV.weak_derivative_mollify

-- 11. Identification variationnelle d'une dissipation
#print axioms LSV.weak_dissipation_identification
#print axioms LSV.quadratic_bound_representation

-- 12. Représentation de formes linéaires sur Lp
#print axioms LSV.lpFunctional_exists_power_density_on_cover

-- 13. Reste de Taylor fort en norme L1
#print axioms LSV.planarTaylorTranslationRemainder_L1

-- 14. Représentant BV d'une inégalité distributionnelle
#print axioms LSV.distribution_entropy_global_BV

-- 15. Entrée en entropie pour les fonctions BV
#print axioms LSV.entropy_entry_from_energy_BV

-- 16. Traces BV aux extrémités
#print axioms LSV.entropy_terminal_finite_trace
#print axioms LSV.corrected_entropy_extended_traces

-- 17. Compacité forte des approximations de Fourier
#print axioms LSV.SelectedFiniteDensitySequence.density_strong_subsequence
#print axioms LSV.SmoothPeriodicScalarCurve.exists_actual_density_strong_subsequence

-- 18. Courbe de probabilités à partir des moments
#print axioms LSV.SelectedFiniteDensitySequence.torusMoment_riesz_probability
#print axioms LSV.SelectedFiniteDensitySequence.torusLaw_continuous

-- 19. Entrée uniforme pour une inégalité de Riccati
#print axioms LSV.riccati_uniform_entry

-- 20. Transport de l'espérance conditionnelle par la loi
#print axioms LSV.conditionalExpectation_of_pair_law

-- 21. Moments positifs et inverses d'un rapport normalisé
#print axioms LSV.probability_calibrated_ratio_moments

-- 22. Invariance par multiplicateur de la variable conditionnante
#print axioms LSV.conditional_variance_bounded_price_multiplier

-- 23. Convergence forte du flux calibré
#print axioms LSV.Calibration.flux_L1_tendsto

-- 24. Convergence du flux mixte avec coefficient non borné
#print axioms LSV.unbounded_mixed_flux_L1_tendsto

-- 25. Complétion borélienne du moment conditionnel
#print axioms LSV.Calibration.completedConditionalMoment_measurable
#print axioms LSV.Calibration.completedConditionalMoment_calibration

-- 26. Existence forte de la diffusion scalaire cible
#print axioms LSV.OriginalLSVCoefficientValues.scalarSDE_exists_strong_solution

-- 27. Unicité trajectorielle de la diffusion scalaire
#print axioms LSV.OriginalLSVCoefficientValues.scalarSDE_pathwise_unique_of_brownian

-- 28. Stabilité et convergence forte des approximations scalaires
#print axioms LSV.OriginalLSVCoefficientValues.scalarApproximation_strong_L2_convergence

-- 29. Unicité de Fokker–Planck pour des probabilités
#print axioms LSV.scalar_fokkerPlanck_probability_curve_unique

-- 30. Moments uniformes du score scalaire
#print axioms LSV.SmoothPeriodicScalarCurve.score_all_moments_uniform

-- 31. Densité scalaire positive et représentation gaussienne
#print axioms LSV.OriginalLSVCoefficientValues.scalarEuler_exists_positive_gaussian_density

-- 32. Moments gaussiens uniformes du facteur approché
#print axioms LSV.OriginalLSVCoefficientValues.classical_actual_uniform_gaussian

-- 33. Moyennes temporelles et enveloppes gaussiennes C3
#print axioms LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve.normalizedEulerGaussianSource_uniform_derivative_envelope

-- 34. Unicité pour des inégalités de Volterra singulières
#print axioms LSV.volterra_zero_of_short_interval_mass
#print axioms LSV.volterra_half_power_zero

-- 35. Lissage préservant une dérive unilatérale
#print axioms LSV.smoothedFactorDrift_uniform_one_sided
#print axioms LSV.smoothedFactorDrift_ae_tendsto

-- 36. Identité et inégalité d'entropie centrée sur le tore
#print axioms LSV.TorusLSVData.centered_entropy_inequality
#print axioms LSV.TorusLSVData.centered_entropy_inequality_price_independent

-- 37. Dérivation temporelle de l'entropie conditionnelle
#print axioms LSV.SmoothEntropyCurve.entropy_derivative
#print axioms LSV.SmoothEntropyCurve.classical_entropy_inequality

-- 38. Existence d'un pas non linéaire positif à marginale prescrite
#print axioms LSV.PeriodicLSVCoefficients.finite_periodic_probability_step

-- 39. Existence périodique et courbe de lois
#print axioms LSV.SmoothPeriodicScalarCurve.exists_periodic_probability_curve

-- 40. Inégalité maximale L2 de Doob en temps continu
#print axioms LSV.continuous_martingale_square_maximal
#print axioms LSV.continuous_martingale_maximal_probability

-- 41. Quatrième moment à partir d'un crochet à vitesse bornée
#print axioms LSV.OriginalLSVCoefficientValues.continuous_bounded_speed_clock_fourth_bound

-- 42. Caractérisation brownienne de Lévy
#print axioms LSV.OriginalLSVCoefficientValues.finiteHorizonBrownian_of_continuous_unit_clock

-- 43. Indépendance gaussienne par fonctions caractéristiques testées
#print axioms LSV.gaussian_independent_of_tested_characteristic

-- 44. Isométrie et unicité de l'intégrale d'Itô construite
#print axioms LSV.OriginalLSVCoefficientValues.IsUniformGridItoIntegral.isometry

-- 45. Reconstruction de deux Browniens et intégrales inverses
#print axioms LSV.OriginalLSVCoefficientValues.local_drivers_exists_global_brownian_reconstruction

-- 46. Versions continues et complétion relative de la filtration
#print axioms LSV.OriginalLSVCoefficientValues.local_martingale_exists_regular_continuous_version

-- 47. Arrêt optionnel continu avec convergence L1
#print axioms LSV.OriginalLSVCoefficientValues.continuous_martingale_stopped_condExp

-- 48. Localisateurs communs de deux martingales locales
#print axioms LSV.OriginalLSVCoefficientValues.continuous_local_martingale_pair_common_bounded_stops

-- 49. Produit d'une martingale et d'une primitive L1
#print axioms LSV.OriginalLSVCoefficientValues.martingalePrimitiveProduct_martingale

-- 50. Extension des tests compacts aux tests lisses localisés
#print axioms LSV.OriginalLSVCoefficientValues.planar_smooth_generator_local_martingale_of_compact_tests

-- 51. Tension des chemins par le quatrième moment
#print axioms LSV.continuousPath_isTight_of_fourth_moment

-- 52. Tension par approximation uniforme en probabilité
#print axioms LSV.isTight_of_uniform_approximation_in_probability

-- 53. Martingale locale positive d'espérance constante
#print axioms LSV.nonnegative_local_martingale_supermartingale
#print axioms LSV.nonnegative_local_martingale_of_constant_expectation

-- 54. Ajout d'une variable initiale et changement de version
#print axioms LSV.local_martingale_add_initial

-- 55. Loi du chemin brownien et indépendance de l'état initial
#print axioms LSV.FiniteHorizonBrownian.indep_initial_path
#print axioms LSV.FiniteHorizonBrownian.input_identDistrib
