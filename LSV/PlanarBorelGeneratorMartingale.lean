import LSV.PlanarPathGeneratorProcess
import LSV.PlanarPathCoefficientL1Budget

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PlanarCoefficientField

theorem pathGeneratorCompensated_measurable (c:PlanarCoefficientField)
    (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (T:ℝ) (hT:0≤T) (t:Icc (0:ℝ) T) :
    Measurable (c.pathGeneratorCompensated φ T hT t) :=
  ((hφ.continuous.measurable.comp (ContinuousMap.measurable_eval t)).sub
    (hφ.continuous.measurable.comp (ContinuousMap.measurable_eval (⟨0,⟨le_rfl,hT⟩⟩:Icc (0:ℝ) T)))).sub
      (planarPathCoefficientIntegral_measurable T hT (c.generator φ) (c.generator_measurable φ hφ) t)

/-- Original Borel generators require occupation integrability, not a
uniform bound or continuity on path space, in the martingale criterion. -/
theorem pathGeneratorCompensated_martingale_of_occupation_past_tests
    (c:PlanarCoefficientField) (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ)
    (A:ℝ) (hA:∀z,|φ z|≤A) (T:ℝ) (hT:0≤T)
    (P:ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hi:Integrable (c.generator φ) ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P)))
    (htest:∀s t:Icc (0:ℝ) T,s≤t→∀F:C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ,PlanarPathPast s F→
      (∫u,F u*(c.pathGeneratorCompensated φ T hT t u-c.pathGeneratorCompensated φ T hT s u)
        ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))=0) :
    Martingale (c.pathGeneratorCompensated φ T hT) (planarNaturalPathFiltration T)
      (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
  have hφi (t:Icc (0:ℝ) T) : Integrable (fun u:C(Icc (0:ℝ) T,ℝ×ℝ)=>φ (u t)) (P:Measure _) :=
    (integrable_const A).mono'
      (hφ.continuous.measurable.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable
      (ae_of_all _ (fun u=>by simpa only [Real.norm_eq_abs] using hA (u t)))
  apply planarPath_martingale_of_measurable_past_tests T P
    (c.pathGeneratorCompensated φ T hT) (c.pathGeneratorCompensated_measurable φ hφ T hT)
    (c.pathGeneratorCompensated_past φ T hT) _ htest
  intro t
  exact ((hφi t).sub (hφi ⟨0,⟨le_rfl,hT⟩⟩)).sub
    (planarPathOccupation_primitive_L1_bound T hT P (c.generator φ) (c.generator_measurable φ hφ) hi t).1

/-- Time continuity of the same Borel generator martingale is a consequence
of the occupation budget, rather than a path-space continuity hypothesis. -/
theorem pathGeneratorCompensated_continuous_time_of_occupation
    (c:PlanarCoefficientField) (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ)
    (T:ℝ) (hT:0≤T) (P:ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hi:Integrable (c.generator φ) ((compactTimeMeasure T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal T hT P) (planarPathMarginal_continuous T hT P))) :
    ∀ᵐu∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)),
      Continuous (fun t=>c.pathGeneratorCompensated φ T hT t u) := by
  filter_upwards [planarPathOccupation_continuous_primitive T hT P (c.generator φ)
    (c.generator_measurable φ hφ) hi] with u hu
  exact ((hφ.continuous.comp u.continuous).sub continuous_const).sub hu

end PlanarCoefficientField
end
end LSV
