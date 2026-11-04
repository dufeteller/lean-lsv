import LSV.Classical.WholeSpaceGaussianFluxDuality
import LSV.SpatialGaussianOccupationL1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d:OriginalLSVCoefficientValues} {hT:0<d.T} {lam:ℝ} {hlam:0≤lam}
    {μ₀:ProbabilityMeasure (ℝ×ℝ)} (C:d.WholeSpaceDensityCurve hT lam hlam μ₀)

theorem generatorCoefficientVector_integrable_occupation
    (H:WholeSpaceGeneratorFluxes C) (i:Fin 4) :
    Integrable (C.generatorCoefficientVector i)
      ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  have h:=C.coefficients_integrable_occupation H
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem timeGaussianFluxVector_measurable
    (H:WholeSpaceGeneratorFluxes C) (ε:ℝ) (i:Fin 4) :
    Measurable (C.timeGaussianFluxVector ε i) :=
  spatialGaussianLawWeight_variable_measurable C.law C.continuous (fun t=>ε*(1+t))
    (by fun_prop) (C.generatorCoefficientVector i) (C.generatorCoefficientVector_measurable H i)

/-- Every actual smoothed coefficient-law flux is space-time integrable,
with the original occupation L1 budget. No uniform bound for a coefficient,
extra moment, or density positivity assumption is introduced. -/
theorem timeGaussianFluxVector_integrable_norm_le
    (H:WholeSpaceGeneratorFluxes C) (ε:ℝ) (hε:0<ε) (i:Fin 4) :
    Integrable (C.timeGaussianFluxVector ε i) ((compactTimeMeasure d.T).prod volume) ∧
      (∫w,‖C.timeGaussianFluxVector ε i w‖ ∂(compactTimeMeasure d.T).prod volume)≤
        ∫w,‖C.generatorCoefficientVector i w‖
          ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  apply spatialGaussianLawWeight_integrable_occupation_norm_le (compactTimeMeasure d.T)
    C.law C.continuous (fun t=>ε*(1+t)) (by fun_prop) _
    (C.generatorCoefficientVector i) (C.generatorCoefficientVector_measurable H i)
    (C.generatorCoefficientVector_integrable_occupation H i)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact mul_pos hε (by linarith [ht.1])

/-- The occupation coefficient budget is exactly the L1 norm of the
corresponding original physical flux, including where the density is zero. -/
theorem generatorCoefficientVector_occupation_norm_eq
    (H:WholeSpaceGeneratorFluxes C) (i:Fin 4) :
    (∫w,‖C.generatorCoefficientVector i w‖
      ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))=
      ∫w,‖d.wholeSpaceGeneratorFluxVector C.density i w‖
        ∂(compactTimeMeasure d.T).prod volume := by
  rw [C.occupation,integral_withDensity_ofReal _ C.density C.measurable.aemeasurable
    (ae_of_all _ C.nonnegative)]
  apply integral_congr_ae
  have ht:∀ᵐw∂(compactTimeMeasure d.T).prod (volume:Measure (ℝ×ℝ)),w.1∈Icc 0 d.T:=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht] with w hw
  rw [C.generatorFluxVector_eq_density H i w hw,norm_mul,Real.norm_of_nonneg (C.nonnegative w)]
  exact mul_comm _ _

/-- Uniform in the smoothing parameter: the true physical fluxes do not
gain L1 mass under spatial Gaussian regularization. -/
theorem timeGaussianFluxVector_integrable_original_norm_le
    (H:WholeSpaceGeneratorFluxes C) (ε:ℝ) (hε:0<ε) (i:Fin 4) :
    Integrable (C.timeGaussianFluxVector ε i) ((compactTimeMeasure d.T).prod volume) ∧
      (∫w,‖C.timeGaussianFluxVector ε i w‖ ∂(compactTimeMeasure d.T).prod volume)≤
        ∫w,‖d.wholeSpaceGeneratorFluxVector C.density i w‖
          ∂(compactTimeMeasure d.T).prod volume := by
  have hh:=C.timeGaussianFluxVector_integrable_norm_le H ε hε i
  rwa [C.generatorCoefficientVector_occupation_norm_eq H i] at hh

/-- The smoothed density has exactly one unit of spatial mass at every
nonnegative time. Its entire space-time mass is the original horizon. -/
theorem timeGaussianDensity_integrable_spacetime_mass
    (ε:ℝ) (hε:0<ε) :
    Integrable (C.timeGaussianDensity ε) ((compactTimeMeasure d.T).prod volume) ∧
      (∫w,C.timeGaussianDensity ε w ∂(compactTimeMeasure d.T).prod volume)=d.T := by
  have hi:=spatialGaussianLawWeight_integrable_occupation_norm_le (compactTimeMeasure d.T)
    C.law C.continuous (fun t=>ε*(1+t)) (by fun_prop)
    (show ∀ᵐt∂compactTimeMeasure d.T,0<ε*(1+t) from by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_pos hε (by linarith [ht.1])) (fun _=>1) measurable_const (integrable_const 1)
  change Integrable (C.timeGaussianDensity ε) ((compactTimeMeasure d.T).prod volume) ∧ _ at hi
  refine ⟨hi.1,?_⟩
  rw [integral_prod _ hi.1]
  have hm:(fun t=>∫z,C.timeGaussianDensity ε (t,z))=ᵐ[compactTimeMeasure d.T](fun _=>1) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (C.timeGaussianDensity_integrable_mass ε hε t ht.1).2
  rw [integral_congr_ae hm]
  simp [compactTimeMeasure,Real.volume_Icc,hT.le]

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
