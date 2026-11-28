import LSV.Classical.OriginalPathCoefficientField
import LSV.StoppedProgressiveL1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d:OriginalLSVCoefficientValues} {hT:0<d.T} {lam:ℝ} {hlam:0≤lam}
    {μ₀:ProbabilityMeasure (ℝ×ℝ)} (C:d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The four original coefficients are integrable on time × the same
global path law. This is derived from its identified occupation measure. -/
theorem original_coefficient_process_integrable_timeLaw
    (H:WholeSpaceGeneratorFluxes C)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hmarg:∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le P t.1=C.law t.1) (i:Fin 4) :
    Integrable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>
      C.generatorCoefficientVector i (w.1,w.2 (scalarTimeClamp d.T hT.le w.1)))
      ((volume.restrict (Ioc 0 d.T)).prod (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))) := by
  have hk : narrowContinuousKernel (planarPathMarginal d.T hT.le P)
      (planarPathMarginal_continuous d.T hT.le P)=ᵐ[compactTimeMeasure d.T]
        narrowContinuousKernel C.law C.continuous := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc:MeasurableSet (Icc (0:ℝ) d.T))]
      with t ht
    exact congrArg (fun ν:ProbabilityMeasure (ℝ×ℝ)=>(ν:Measure (ℝ×ℝ))) (hmarg ⟨t,ht⟩)
  have hi : Integrable (C.generatorCoefficientVector i)
      ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le P)
        (planarPathMarginal_continuous d.T hT.le P)) := by
    rw [Measure.compProd_congr hk]
    exact C.generatorCoefficientVector_integrable_occupation H i
  rw [planarPathOccupation_eq_map d.T hT.le P] at hi
  have hev : Measurable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>
      (w.1,w.2 (scalarTimeClamp d.T hT.le w.1))) := by fun_prop
  have hp:=(integrable_map_measure (C.generatorCoefficientVector_measurable H i).aestronglyMeasurable
    hev.aemeasurable).mp hi
  exact hp.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)

/-- Drift and covariance entries of the original planar field inherit
the same four physical-flux budgets on the very same path law. -/
theorem original_path_field_coefficients_integrable_timeLaw
    (H:WholeSpaceGeneratorFluxes C)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hmarg:∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le P t.1=C.law t.1) :
    (∀i:Fin 2,Integrable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>
      (C.originalPathField H).drift i (w.1,w.2 (scalarTimeClamp d.T hT.le w.1)))
        ((volume.restrict (Ioc 0 d.T)).prod (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))) ∧
    (∀i:Fin 3,Integrable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>
      (C.originalPathField H).covariance i (w.1,w.2 (scalarTimeClamp d.T hT.le w.1)))
        ((volume.restrict (Ioc 0 d.T)).prod (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))) := by
  have hi:=C.original_coefficient_process_integrable_timeLaw H P hmarg
  constructor
  · intro i
    fin_cases i
    · exact (hi 0).neg.div_const 2
    · exact hi 3
  · intro i
    fin_cases i
    · exact hi 0
    · exact hi 1
    · exact hi 2

/-- Arbitrary stopping in the constructed relative completion keeps the
original coefficients progressive and L1. These are concrete budgets for
the drift-removal product argument, not added moment assumptions. -/
theorem original_stopped_coefficient_process_integrable_timeLaw
    (H:WholeSpaceGeneratorFluxes C)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hmarg:∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le P t.1=C.law t.1)
    (i:Fin 4) (τ:C(Icc (0:ℝ) d.T,ℝ×ℝ)→Icc (0:ℝ) d.T)
    (hτ:IsStoppingTime (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
      (planarNaturalPathFiltration d.T)) (fun u=>(τ u:WithTop (Icc (0:ℝ) d.T)))) :
    let U:=fun (t:Icc (0:ℝ) d.T) (u:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>C.generatorCoefficientVector i (t.1,u t)
    Integrable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>
      d.progressiveRealExtension hT.le (stoppedIntegrand U τ) w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))) := by
  let U:=fun (t:Icc (0:ℝ) d.T) (u:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>C.generatorCoefficientVector i (t.1,u t)
  have hp:=planarPathCoefficient_progressive d.T (C.generatorCoefficientVector i)
    (C.generatorCoefficientVector_measurable H i)
  have hU:IsStronglyProgressive (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
      (planarNaturalPathFiltration d.T)) U := by
    intro t
    exact (hp t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (le_relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T) t)))
  apply d.stoppedIntegrand_integrable_timeLaw hT.le (P:Measure _) _ U hU _ τ hτ
  have he : (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>d.progressiveRealExtension hT.le U w.1 w.2)=ᵐ[
      (volume.restrict (Ioc 0 d.T)).prod (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))]
      (fun w=>C.generatorCoefficientVector i (w.1,w.2 (scalarTimeClamp d.T hT.le w.1))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with w hw
    dsimp only [progressiveRealExtension,U]
    rw [scalarTimeClamp_value d.T hT.le w.1 ⟨hw.1.le,hw.2⟩]
  exact (C.original_coefficient_process_integrable_timeLaw H P hmarg i).congr he.symm

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
