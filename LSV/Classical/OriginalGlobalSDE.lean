import LSV.Classical.OriginalGlobalBrownianReconstruction

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C)

theorem original_price_compensated_eq (t : Icc (0 : ℝ) d.T)
    (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) :
    (C.originalPathField H).pathCompensated d.T hT.le 0 t u =
      (u t).1 - (u ⟨0, le_rfl, hT.le⟩).1 +
        planarPathCoefficientIntegral (d.wholeSpaceEffectiveVariance C.density) d.T hT.le t u / 2 := by
  simp only [PlanarCoefficientField.pathCompensated, planarPathCoordinate, originalPathField,
    generatorCoefficientVector, Matrix.cons_val_zero, ite_true, planarPathCoefficientIntegral,
    integral_div, integral_neg]
  ring

theorem original_factor_compensated_eq (t : Icc (0 : ℝ) d.T)
    (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) :
    (C.originalPathField H).pathCompensated d.T hT.le 1 t u =
      (u t).2 - (u ⟨0, le_rfl, hT.le⟩).2 -
        planarPathCoefficientIntegral (fun w => d.b (w.1, w.2.2)) d.T hT.le t u := by
  rfl

/-- The original SDE on its constructed canonical probability space.
Both stochastic integrals are constructed local Ito integrals, and the
equations hold on one full-probability event for every time. The same
covariance law retains the initial distribution, marginals and occupation. -/
structure OriginalSDEPathLaw where
  covarianceLaw : C.OriginalCovariancePathLaw H
  stateAdapted : StronglyAdapted
    (relativeCompletedFiltration (covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
      (planarNaturalPathFiltration d.T)) (fun t (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) => u t)
  driftPathIntegrable : ∀ᵐ u ∂(covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)),
    IntegrableOn (fun s => d.wholeSpaceEffectiveVariance C.density
      (s, u (scalarTimeClamp d.T hT.le s))) (Ioc 0 d.T) ∧
    IntegrableOn (fun s => d.b (s, (u (scalarTimeClamp d.T hT.le s)).2)) (Ioc 0 d.T)
  W : C(Icc (0 : ℝ) d.T, ℝ × ℝ) → C(Icc (0 : ℝ) d.T, ℝ)
  B : C(Icc (0 : ℝ) d.T, ℝ × ℝ) → C(Icc (0 : ℝ) d.T, ℝ)
  priceIntegral : C(Icc (0 : ℝ) d.T, ℝ × ℝ) → C(Icc (0 : ℝ) d.T, ℝ)
  factorIntegral : C(Icc (0 : ℝ) d.T, ℝ × ℝ) → C(Icc (0 : ℝ) d.T, ℝ)
  priceBrownian : FiniteHorizonBrownian d.T hT.le
    (covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
    (relativeCompletedFiltration (covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
      (planarNaturalPathFiltration d.T)) (fun t u => W u t)
  factorBrownian : FiniteHorizonBrownian d.T hT.le
    (covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
    (relativeCompletedFiltration (covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
      (planarNaturalPathFiltration d.T)) (fun t u => B u t)
  correlation : Martingale (fun t u => W u t * B u t - d.bracketDensityPrimitive
    (d.progressiveRealExtension hT.le C.originalCorrelationProcess) t u)
    (relativeCompletedFiltration (covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
      (planarNaturalPathFiltration d.T)) (covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
  priceIto : d.IsContinuousLocalUnitClockItoIntegral hT.le
    (covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
    (relativeCompletedFiltration (covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
      (planarNaturalPathFiltration d.T)) (fun t u => W u t)
    (d.progressiveRealExtension hT.le
      (fun t u => Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.1, u t)))) priceIntegral
  factorIto : d.IsContinuousLocalUnitClockItoIntegral hT.le
    (covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
    (relativeCompletedFiltration (covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
      (planarNaturalPathFiltration d.T)) (fun t u => B u t)
    (d.progressiveRealExtension hT.le (fun t u => d.eta (t.1, (u t).2))) factorIntegral
  equations : ∀ᵐ u ∂(covarianceLaw.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)),
    ∀ t : Icc (0 : ℝ) d.T,
      (u t).1 = (u ⟨0, le_rfl, hT.le⟩).1 -
        planarPathCoefficientIntegral (d.wholeSpaceEffectiveVariance C.density) d.T hT.le t u / 2 + priceIntegral u t ∧
      (u t).2 = (u ⟨0, le_rfl, hT.le⟩).2 +
        planarPathCoefficientIntegral (fun w => d.b (w.1, w.2.2)) d.T hT.le t u + factorIntegral u t

theorem exists_original_sde_path_law [Fact ((0 : ℝ) ≤ d.T)]
    (P : C.OriginalCovariancePathLaw H) : Nonempty (C.OriginalSDEPathLaw H) := by
  obtain ⟨W, B, I, J, hW, hB, hcorr, hI, hJ, he⟩ :=
    C.exists_original_global_brownian_reconstruction H P
  have hs : (fun (t : Icc (0 : ℝ) d.T) (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) =>
      Real.sqrt (C.originalCovarianceDensity H 2 t u)) =
      (fun t u => d.eta (t.1, (u t).2)) := by
    funext t u
    exact Real.sqrt_sq (d.eta_bounds t.1 t.2 (u t).2).1.le
  rw [hs] at hJ
  obtain ⟨hD, hCov⟩ := C.original_path_field_coefficients_integrable_timeLaw H P.pathLaw P.marginals
  refine ⟨{
    covarianceLaw := P
    stateAdapted := ?_
    driftPathIntegrable := ?_
    W := W
    B := B
    priceIntegral := I
    factorIntegral := J
    priceBrownian := hW
    factorBrownian := hB
    correlation := hcorr
    priceIto := hI
    factorIto := hJ
    equations := ?_
  }⟩
  · have hn : StronglyAdapted (planarNaturalPathFiltration d.T)
        (fun t (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) => u t) :=
      Filtration.stronglyAdapted_natural (fun t =>
        (by fun_prop : Continuous (fun u : C(Icc (0 : ℝ) d.T, ℝ × ℝ) => u t)).stronglyMeasurable)
    exact fun t => (hn t).mono (le_relativeCompletedFiltration _ _ t)
  · filter_upwards [(hCov 0).prod_left_ae, (hD 1).prod_left_ae] with u hp hf
    exact ⟨hp, hf⟩
  · filter_upwards [he] with u hu
    intro t
    have hp := (hu t).1.trans (C.original_price_compensated_eq H t u)
    have hf := (hu t).2.trans (C.original_factor_compensated_eq H t u)
    constructor <;> linarith

end WholeSpaceDensityCurve

/-- Full stochastic reconstruction from the original analytic hypotheses.
No Fokker--Planck curve, path law, Brownian motion, stochastic integral or
martingale identity is assumed in the inputs. -/
theorem original_whole_space_sde
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 < lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t, x)) (fun x => D (t, x)) ∧
      HasWeakScalarDerivative (fun x => D (t, x)) (fun x => DD (t, x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t, x))) :
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      ∃ H : WholeSpaceGeneratorFluxes C, Nonempty (C.OriginalSDEPathLaw H) := by
  letI : Fact ((0 : ℝ) ≤ d.T) := ⟨hT.le⟩
  obtain ⟨C, H, ⟨P⟩⟩ := d.original_whole_space_covariance_martingale_problem hT lam hlam μ₀ hi₀
    h K hK D DD hDm hDDm hb hsec hc
  exact ⟨C, H, C.exists_original_sde_path_law H P⟩

end OriginalLSVCoefficientValues
end
end LSV
