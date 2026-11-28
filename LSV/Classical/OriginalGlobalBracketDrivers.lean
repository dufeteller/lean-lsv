import LSV.Classical.OriginalGlobalCovarianceLaw
import LSV.LocalMartingaleIndistinguishable
import LSV.RegularProgressivePrimitive
import LSV.LocalizedBracketNormalization

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C)

/-- The original covariance density evaluated on the canonical path. -/
def originalCovarianceDensity (k : Fin 3) (t : Icc (0 : ℝ) d.T)
    (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) : ℝ :=
  (C.originalPathField H).covariance k (t.1, u t)

theorem originalCovarianceDensity_progressive (k : Fin 3) :
    IsStronglyProgressive (planarNaturalPathFiltration d.T) (C.originalCovarianceDensity H k) :=
  planarPathCoefficient_progressive d.T _ ((C.originalPathField H).covariance_measurable k)

theorem originalCovarianceDensity_primitive (k : Fin 3)
    (t : Icc (0 : ℝ) d.T) (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) :
    d.progressivePrimitive hT.le (C.originalCovarianceDensity H k) t u =
      (C.originalPathField H).pathCovariance d.T hT.le k t u := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change (C.originalPathField H).covariance k
    ((scalarTimeClamp d.T hT.le s).1, u (scalarTimeClamp d.T hT.le s)) = _
  rw [scalarTimeClamp_value d.T hT.le s ⟨hs.1.le, hs.2.trans t.2.2⟩]

theorem originalCovarianceDensity_path_integrable (P : C.OriginalCovariancePathLaw H) (k : Fin 3) :
    ∀ᵐ u ∂(P.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)),
      IntegrableOn (fun s => d.progressiveRealExtension hT.le
        (C.originalCovarianceDensity H k) s u) (Ioc 0 d.T) := by
  have hi := (C.original_path_field_coefficients_integrable_timeLaw H P.pathLaw P.marginals).2 k
  filter_upwards [hi.prod_left_ae] with u hu
  apply hu.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change (C.originalPathField H).covariance k (s, u (scalarTimeClamp d.T hT.le s)) =
    (C.originalPathField H).covariance k
      ((scalarTimeClamp d.T hT.le s).1, u (scalarTimeClamp d.T hT.le s))
  rw [scalarTimeClamp_value d.T hT.le s ⟨hs.1.le, hs.2⟩]

theorem originalDiagonalDensity_positive (i : Fin 2) (t : Icc (0 : ℝ) d.T)
    (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) :
    0 < C.originalCovarianceDensity H (PlanarCoefficientField.coordinateCovarianceIndex i i) t u := by
  fin_cases i
  · exact C.effectiveVariance_positive H (t.1, u t) t.2
  · exact sq_pos_of_pos (d.eta_bounds t.1 t.2 (u t).2).1

/-- Every original covariance primitive has an adapted, everywhere continuous
version. The diagonal versions are increasing. Only one null set is removed
per component, and the original covariance densities are unchanged. -/
theorem exists_regular_original_covariances [Fact ((0 : ℝ) ≤ d.T)]
    (P : C.OriginalCovariancePathLaw H) :
    ∃ A : Fin 3 → Icc (0 : ℝ) d.T → C(Icc (0 : ℝ) d.T, ℝ × ℝ) → ℝ,
      (∀ k, StronglyAdapted
        (relativeCompletedFiltration (P.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
          (planarNaturalPathFiltration d.T)) (A k)) ∧
      (∀ k u, Continuous (A k · u)) ∧ (∀ k u, A k ⊥ u = 0) ∧
      (∀ i u, Monotone (A (PlanarCoefficientField.coordinateCovarianceIndex i i) · u)) ∧
      (∀ᵐ u ∂(P.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)), ∀ k t,
        A k t u = (C.originalPathField H).pathCovariance d.T hT.le k t u) := by
  classical
  have hh (k : Fin 3) := d.exists_regular_progressive_primitive hT.le
    (P.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)) (planarNaturalPathFiltration d.T)
    (C.originalCovarianceDensity H k) (C.originalCovarianceDensity_progressive H k)
    (C.originalCovarianceDensity_path_integrable H P k)
  choose A ha hc hz hm he using hh
  refine ⟨A, ha, hc, hz, ?_, ?_⟩
  · intro i
    exact hm _ (fun t u => (C.originalDiagonalDensity_positive H i t u).le)
  · have heall := ae_all_iff.mpr he
    filter_upwards [heall] with u hu
    exact fun k t => (hu k t).trans (C.originalCovarianceDensity_primitive H k t u)

/-- The two diagonal conductors required by Brownian normalization are now
constructed from the original covariance law, rather than supplied as data. -/
theorem exists_original_positive_bracket_drivers [Fact ((0 : ℝ) ≤ d.T)]
    (P : C.OriginalCovariancePathLaw H) :
    ∃ L : Fin 2 → d.PositiveLocalBracketDriver hT
        (P.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
        (relativeCompletedFiltration (P.pathLaw : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
          (planarNaturalPathFiltration d.T)),
      (∀ i, (L i).driver = P.coordinate i) ∧
      (∀ i, (L i).density = C.originalCovarianceDensity H
        (PlanarCoefficientField.coordinateCovarianceIndex i i)) := by
  classical
  let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := P.pathLaw
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  obtain ⟨A, ha, hc, hz, hm, he⟩ := C.exists_regular_original_covariances H P
  have hp (k : Fin 3) : IsStronglyProgressive ℱ (C.originalCovarianceDensity H k) := by
    intro t
    exact (C.originalCovarianceDensity_progressive H k t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hs (i : Fin 2) : ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ
      (fun t u => (P.coordinate i t u)^2 - A (PlanarCoefficientField.coordinateCovarianceIndex i i) t u) μ := by
    apply d.local_martingale_congr_indistinguishable hT μ ℱ
      (fun t u => P.coordinate i t u * P.coordinate i t u -
        (C.originalPathField H).pathCovariance d.T hT.le
          (PlanarCoefficientField.coordinateCovarianceIndex i i) t u)
      _ (P.covariance_local i i)
    · intro u
      change P.coordinate i ⟨0, le_rfl, hT.le⟩ u * P.coordinate i ⟨0, le_rfl, hT.le⟩ u - _ = 0
      rw [P.coordinate_initial]
      change 0 * 0 - (C.originalPathField H).pathCovariance d.T hT.le
        (PlanarCoefficientField.coordinateCovarianceIndex i i) ⟨0, le_rfl, hT.le⟩ u = 0
      rw [(C.originalPathField H).pathCovariance_zero]
      ring
    · intro t
      exact ((P.coordinate_adapted i t).pow 2).sub (ha _ t)
    · intro u
      exact ((P.coordinate_continuous i u).pow 2).sub (hc _ u)
    · filter_upwards [he] with u hu
      intro t
      rw [hu]
      ring
  have hex (i : Fin 2) : ∃ L : d.PositiveLocalBracketDriver hT μ ℱ,
      L.driver = P.coordinate i ∧
      L.density = C.originalCovarianceDensity H (PlanarCoefficientField.coordinateCovarianceIndex i i) := by
    refine ⟨{
      driver := P.coordinate i
      compensator := A (PlanarCoefficientField.coordinateCovarianceIndex i i)
      density := C.originalCovarianceDensity H (PlanarCoefficientField.coordinateCovarianceIndex i i)
      driver_continuous := P.coordinate_continuous i
      driver_zero := P.coordinate_initial i
      compensator_adapted := ha _
      compensator_continuous := hc _
      compensator_monotone := hm i
      compensator_zero := hz _
      driver_local := P.coordinate_local i
      square_local := hs i
      density_progressive := hp _
      density_positive := C.originalDiagonalDensity_positive H i
      density_path_integrable := C.originalCovarianceDensity_path_integrable H P _
      compensator_actual := ?_
    }, rfl, rfl⟩
    filter_upwards [he] with u hu
    intro t
    exact (hu _ t).trans (C.originalCovarianceDensity_primitive H _ t u).symm
  choose L hdriver hdensity using hex
  exact ⟨L, hdriver, hdensity⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
