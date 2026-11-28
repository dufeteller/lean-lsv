import LSV.Classical.WholeSpaceGaussianGlobalPathLimit
import LSV.PlanarBorelGeneratorMartingale
import LSV.PlanarGeneratorTestBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The original nonlinear LSV field built from the same limiting density,
with its completed true conditional moment and without any regularization. -/
def originalPathField (H:WholeSpaceGeneratorFluxes C) : PlanarCoefficientField where
  drift := ![fun w=>-C.generatorCoefficientVector 0 w/2,C.generatorCoefficientVector 3]
  covariance := ![C.generatorCoefficientVector 0,C.generatorCoefficientVector 1,C.generatorCoefficientVector 2]
  drift_measurable := by
    intro i
    fin_cases i
    · exact (C.generatorCoefficientVector_measurable H 0).neg.div_const 2
    · exact C.generatorCoefficientVector_measurable H 3
  covariance_measurable := by
    intro i
    fin_cases i
    · exact C.generatorCoefficientVector_measurable H 0
    · exact C.generatorCoefficientVector_measurable H 1
    · exact C.generatorCoefficientVector_measurable H 2

theorem originalPathField_generator_eq (H:WholeSpaceGeneratorFluxes C)
    (φ:ℝ×ℝ→ℝ) (w:ℝ×(ℝ×ℝ)) :
    (C.originalPathField H).generator φ w=d.wholeSpaceGenerator C.density φ w := by
  rw [PlanarCoefficientField.generator_formula]
  norm_num [originalPathField,generatorCoefficientVector,wholeSpaceGenerator]
  ring

theorem originalPathField_generator_integrable (H:WholeSpaceGeneratorFluxes C)
    (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) :
    Integrable ((C.originalPathField H).generator φ)
      ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  have h₀ := C.generatorCoefficientVector_integrable_occupation H 0
  have h₁ := C.generatorCoefficientVector_integrable_occupation H 1
  have h₂ := C.generatorCoefficientVector_integrable_occupation H 2
  have h₃ := C.generatorCoefficientVector_integrable_occupation H 3
  have hi (i:Fin 5) : Integrable ((C.originalPathField H).generatorVector i)
      ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) := by
    fin_cases i
    · exact h₀.neg.div_const 2
    · exact h₃
    · exact h₀.div_const 2
    · exact h₁
    · exact h₂.div_const 2
  obtain ⟨B,hB,L,hjet⟩ := compact_spatialDifferentialJet_bounds_lipschitz φ hφ hc
  unfold PlanarCoefficientField.generator spatialLinearGenerator
  apply integrable_finsetSum
  intro i _
  exact (hi i).bdd_mul
    (((spatialTestJet_smooth φ hφ i.succ).continuous.measurable.comp measurable_snd).aestronglyMeasurable)
    (ae_of_all _ (fun w=>(hjet i).1 w.2))

/-- On the extracted global law, all analytic requirements for the Borel
generator martingale criterion follow from the same original flux budget.
The remaining past-test identities are stated explicitly, not assumed to
follow merely from the Fokker--Planck marginals. -/
theorem original_generator_martingale_of_past_tests
    (H:WholeSpaceGeneratorFluxes C) (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hmarg:∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le P t.1=C.law t.1)
    (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ)
    (htest:∀s t:Icc (0:ℝ) d.T,s≤t→∀F:C(Icc (0:ℝ) d.T,ℝ×ℝ)→ᵇℝ,PlanarPathPast s F→
      (∫u,F u*((C.originalPathField H).pathGeneratorCompensated φ d.T hT.le t u-
        (C.originalPathField H).pathGeneratorCompensated φ d.T hT.le s u)
        ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))=0) :
    Martingale ((C.originalPathField H).pathGeneratorCompensated φ d.T hT.le)
      (planarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) := by
  have hk : narrowContinuousKernel (planarPathMarginal d.T hT.le P)
      (planarPathMarginal_continuous d.T hT.le P)=ᵐ[compactTimeMeasure d.T]
        narrowContinuousKernel C.law C.continuous := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc:MeasurableSet (Icc (0:ℝ) d.T))]
      with t ht
    exact congrArg (fun ν:ProbabilityMeasure (ℝ×ℝ)=>(ν:Measure (ℝ×ℝ))) (hmarg ⟨t,ht⟩)
  obtain ⟨B,hB⟩ := hφ.continuous.bounded_above_of_compact_support hc
  apply (C.originalPathField H).pathGeneratorCompensated_martingale_of_occupation_past_tests
    φ hφ B (fun z=>by simpa only [Real.norm_eq_abs] using hB z) d.T hT.le P _ htest
  rw [Measure.compProd_congr hk]
  exact C.originalPathField_generator_integrable H φ hφ hc

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
