import LSV.Classical.WholeSpaceTimeGaussianRegularization
import LSV.Classical.WholeSpaceGaussianTestEquation
import LSV.SpatialGaussianTestDuality

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Coefficients of the four physical fluxes, before Gaussian smoothing
and before adding heat covariance. -/
def generatorCoefficientVector : Fin 4→ℝ×(ℝ×ℝ)→ℝ :=
  ![d.wholeSpaceEffectiveVariance C.density,d.wholeSpaceMixedCovariance C.density,
    fun w=>d.eta (w.1,w.2.2)^2,fun w=>d.b (w.1,w.2.2)]

theorem generatorCoefficientVector_measurable (H : WholeSpaceGeneratorFluxes C) (i : Fin 4) :
    Measurable (C.generatorCoefficientVector i) := by
  fin_cases i
  · exact C.effectiveVariance_measurable H
  · exact C.mixedCovariance_measurable H
  · exact (d.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd)).pow_const 2
  · exact d.b_measurable.comp (measurable_fst.prodMk measurable_snd.snd)

theorem generatorCoefficientVector_integrable_slices (H : WholeSpaceGeneratorFluxes C) :
    ∀ᵐ t ∂compactTimeMeasure d.T,∀i : Fin 4,
      Integrable (fun z=>C.generatorCoefficientVector i (t,z)) (C.law t : Measure (ℝ×ℝ)) := by
  filter_upwards [C.coefficients_integrable_slices H] with t hi
  intro i
  fin_cases i
  · exact hi.1
  · exact hi.2.1
  · exact hi.2.2.1
  · exact hi.2.2.2

theorem generatorFluxVector_eq_density (H : WholeSpaceGeneratorFluxes C)
    (i : Fin 4) (w : ℝ×(ℝ×ℝ)) (ht : w.1∈Icc 0 d.T) :
    d.wholeSpaceGeneratorFluxVector C.density i w=
      C.generatorCoefficientVector i w*C.density w := by
  fin_cases i
  · exact d.wholeSpacePriceFlux_eq_density C.density w
  · exact C.mixedFlux_eq_density H w ht
  · rfl
  · rfl

/-- Convolution of each signed coefficient-law measure, not convolution
of the coefficient alone. -/
def timeGaussianFluxVector (ε : ℝ) : Fin 4→ℝ×(ℝ×ℝ)→ℝ :=
  fun i w=>spatialGaussianLawWeight (C.law w.1) (ε*(1+w.1))
    (fun y=>C.generatorCoefficientVector i (w.1,y)) w.2

theorem gaussian_generator_source_duality (H : WholeSpaceGeneratorFluxes C)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∀ᵐ t ∂compactTimeMeasure d.T,∀A : ℝ,0<A→
      (∫z,∑i : Fin 4,spatialGeneratorJet (spatialGaussianTest A φ) i z*
        d.wholeSpaceGeneratorFluxVector C.density i (t,z))=
      ∫z,∑i : Fin 4,spatialGeneratorJet φ i z*
        spatialGaussianLawWeight (C.law t) A (fun y=>C.generatorCoefficientVector i (t,y)) z := by
  have hgc:=spatialGeneratorJet_compact φ hc
  filter_upwards [C.generatorCoefficientVector_integrable_slices H,C.density_slices,
    ae_restrict_mem measurableSet_Icc] with t hi hrep ht
  intro A hA
  have hp (i : Fin 4) :
      Integrable (fun z=>spatialGeneratorJet φ i z*
        spatialGaussianLawWeight (C.law t) A (fun y=>C.generatorCoefficientVector i (t,y)) z) volume ∧
      Integrable (fun y=>spatialGaussianTest A (spatialGeneratorJet φ i) y*
        C.generatorCoefficientVector i (t,y)) (C.law t : Measure (ℝ×ℝ)) ∧
      (∫z,spatialGeneratorJet φ i z*
        spatialGaussianLawWeight (C.law t) A (fun y=>C.generatorCoefficientVector i (t,y)) z)=
        ∫y,spatialGaussianTest A (spatialGeneratorJet φ i) y*
          C.generatorCoefficientVector i (t,y) ∂(C.law t : Measure (ℝ×ℝ)) := by
    obtain ⟨B,hB⟩:=(spatialGeneratorJet_smooth φ hφ i).continuous.bounded_above_of_compact_support (hgc i)
    exact spatialGaussianTest_law_pairing (C.law t) A hA _
      ((C.generatorCoefficientVector_measurable H i).comp (measurable_const.prodMk measurable_id))
      (hi i) _ (spatialGeneratorJet_smooth φ hφ i).continuous.measurable B hB
  have he : (∫z,∑i : Fin 4,spatialGaussianTest A (spatialGeneratorJet φ i) z*
      C.generatorCoefficientVector i (t,z) ∂(C.law t : Measure (ℝ×ℝ)))=
      ∫z,∑i : Fin 4,spatialGeneratorJet (spatialGaussianTest A φ) i z*
        d.wholeSpaceGeneratorFluxVector C.density i (t,z) := by
    rw [hrep,integral_withDensity_ofReal volume (fun z=>C.density (t,z))
      (C.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ (fun z=>C.nonnegative (t,z)))]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    simp_rw [Finset.mul_sum,spatialGaussianTest_generatorJet A hA φ hφ hc,
      C.generatorFluxVector_eq_density H _ (t,z) ht]
    apply Finset.sum_congr rfl
    intro i _
    change C.density (t,z)*(spatialGaussianTest A (spatialGeneratorJet φ i) z*
      C.generatorCoefficientVector i (t,z))=_
    ring
  rw [←he,integral_finsetSum _ (fun i _=>(hp i).2.1),
    integral_finsetSum _ (fun i _=>(hp i).1)]
  exact Finset.sum_congr rfl (fun i _=>(hp i).2.2.symm)

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
