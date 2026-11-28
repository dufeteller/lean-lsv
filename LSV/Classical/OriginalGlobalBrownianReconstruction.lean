import LSV.Classical.OriginalGlobalBracketDrivers
import LSV.LocalizedGlobalBrownianReconstruction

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

def originalCorrelationProcess (_curve : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (t : Icc (0 : ℝ) d.T)
    (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) : ℝ := d.rho (t.1, u t)

theorem originalCorrelationProcess_progressive :
    IsStronglyProgressive (planarNaturalPathFiltration d.T) C.originalCorrelationProcess :=
  planarPathCoefficient_progressive d.T _ d.rho_measurable

theorem originalMixedDensity_factorization (t : Icc (0 : ℝ) d.T)
    (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) :
    C.originalCovarianceDensity H 1 t u = C.originalCorrelationProcess t u *
      Real.sqrt (C.originalCovarianceDensity H 0 t u) *
      Real.sqrt (C.originalCovarianceDensity H 2 t u) := by
  change d.rho (t.1, u t) * d.eta (t.1, (u t).2) *
    Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.1, u t)) =
    d.rho (t.1, u t) * Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.1, u t)) *
      Real.sqrt (d.eta (t.1, (u t).2)^2)
  rw [Real.sqrt_sq (d.eta_bounds t.1 t.2 (u t).2).1.le]
  ring

/-- Brownian reconstruction on the same original global path law, with
the actual original correlation and both actual diagonal densities.
The inverse integrals equal the original drift-compensated coordinates
on one event simultaneously for all times. -/
theorem exists_original_global_brownian_reconstruction [Fact ((0 : ℝ) ≤ d.T)]
    (P : C.OriginalCovariancePathLaw H) :
    let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := P.pathLaw
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    ∃ W B I J : C(Icc (0 : ℝ) d.T, ℝ × ℝ) → C(Icc (0 : ℝ) d.T, ℝ),
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u => W u t) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u => B u t) ∧
      Martingale (fun t u => W u t * B u t - d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le C.originalCorrelationProcess) t u) ℱ μ ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => W u t)
        (d.progressiveRealExtension hT.le (fun t u => Real.sqrt (C.originalCovarianceDensity H 0 t u))) I ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => B u t)
        (d.progressiveRealExtension hT.le (fun t u => Real.sqrt (C.originalCovarianceDensity H 2 t u))) J ∧
      (∀ᵐ u ∂μ, ∀ t,
        I u t = (C.originalPathField H).pathCompensated d.T hT.le 0 t u ∧
        J u t = (C.originalPathField H).pathCompensated d.T hT.le 1 t u) := by
  classical
  let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := P.pathLaw
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  obtain ⟨L, hdriver, hdensity⟩ := C.exists_original_positive_bracket_drivers H P
  obtain ⟨A, ha, hc, hz, _, he⟩ := C.exists_regular_original_covariances H P
  have hρ : IsStronglyProgressive ℱ C.originalCorrelationProcess := by
    intro t
    exact (C.originalCorrelationProcess_progressive t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hρb : ∀ t u, |C.originalCorrelationProcess t u| ≤ 1 := by
    intro t u
    exact (d.rho_bound t.1 t.2 (u t).1 (u t).2).trans d.rhoStar_lt_one.le
  have hmixed : (fun t u => C.originalCorrelationProcess t u *
      Real.sqrt ((L 0).density t u) * Real.sqrt ((L 1).density t u)) =
      C.originalCovarianceDensity H 1 := by
    funext t u
    rw [hdensity 0, hdensity 1]
    exact (C.originalMixedDensity_factorization H t u).symm
  have hAe : ∀ᵐ u ∂μ, ∀ t, A 1 t u = d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun t u => C.originalCorrelationProcess t u *
        Real.sqrt ((L 0).density t u) * Real.sqrt ((L 1).density t u))) t u := by
    rw [hmixed]
    filter_upwards [he] with u hu
    exact fun t => (hu 1 t).trans (C.originalCovarianceDensity_primitive H 1 t u).symm
  have hAlocal : ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ
      (fun t u => (L 0).driver t u * (L 1).driver t u - A 1 t u) μ := by
    rw [hdriver 0, hdriver 1]
    apply d.local_martingale_congr_indistinguishable hT μ ℱ
      (fun t u => P.coordinate 0 t u * P.coordinate 1 t u -
        (C.originalPathField H).pathCovariance d.T hT.le 1 t u)
      _ (P.covariance_local 0 1)
    · intro u
      change P.coordinate 0 ⟨0, le_rfl, hT.le⟩ u * P.coordinate 1 ⟨0, le_rfl, hT.le⟩ u -
        (C.originalPathField H).pathCovariance d.T hT.le 1 ⟨0, le_rfl, hT.le⟩ u = 0
      rw [P.coordinate_initial 0 u, P.coordinate_initial 1 u]
      change 0 * 0 - (C.originalPathField H).pathCovariance d.T hT.le 1 ⟨0, le_rfl, hT.le⟩ u = 0
      rw [(C.originalPathField H).pathCovariance_zero]
      ring
    · intro t
      exact ((P.coordinate_adapted 0 t).mul (P.coordinate_adapted 1 t)).sub (ha 1 t)
    · intro u
      exact ((P.coordinate_continuous 0 u).mul (P.coordinate_continuous 1 u)).sub (hc 1 u)
    · filter_upwards [he] with u hu
      exact fun t => by rw [hu 1 t]
  obtain ⟨W, B, I, J, hW, hB, hcorr, hI, hJ, hIJ⟩ :=
    d.local_drivers_exists_global_brownian_reconstruction hT μ ℱ (L 0) (L 1) (A 1)
      C.originalCorrelationProcess (hc 1) (hz 1) hρ hρb hAe hAlocal
  simp only [ℱ, relativeCompletedFiltration_idempotent] at hW hB hcorr hI hJ
  have hL0 : (L 0).density = C.originalCovarianceDensity H 0 := hdensity 0
  have hL1 : (L 1).density = C.originalCovarianceDensity H 2 := hdensity 1
  rw [hL0] at hI
  rw [hL1] at hJ
  refine ⟨W, B, I, J, hW, hB, hcorr, hI, hJ, ?_⟩
  filter_upwards [hIJ, P.coordinate_original] with u hu hv
  intro t
  constructor
  · exact (hu t).1.trans (by rw [hdriver 0]; exact hv 0 t)
  · exact (hu t).2.trans (by rw [hdriver 1]; exact hv 1 t)

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
