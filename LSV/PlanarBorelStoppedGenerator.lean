import LSV.PlanarBorelGeneratorMartingale
import LSV.LocalizedAEContinuousMartingaleStopping
import LSV.BoundedStoppedDriftTightness
import LSV.PlanarTightnessFromStopped

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- The stopped compensation is genuinely Borel even when the primitive
has continuous paths only almost surely. -/
theorem stoppedGeneratorCompensated_measurable (c:PlanarCoefficientField)
    (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (T:ℝ) (hT:0≤T)
    (R:ℝ) (t:Icc (0:ℝ) T) :
    Measurable (fun u:C(Icc (0:ℝ) T,ℝ×ℝ)=>
      c.pathGeneratorCompensated φ T hT (min t (planarPathExit T hT R u)) u) := by
  have hv : Measurable (fun u:C(Icc (0:ℝ) T,ℝ×ℝ)=>φ (u (min t (planarPathExit T hT R u)))) :=
    hφ.continuous.measurable.comp ((ContinuousMap.measurable_eval t).comp
      (planarExitStoppedPath_measurable T hT R))
  exact (hv.sub (hφ.continuous.measurable.comp (ContinuousMap.measurable_eval
    (⟨0,le_rfl,hT⟩:Icc (0:ℝ) T)))).sub
      (planarKilledPrimitive_measurable T hT R (c.generator φ) (c.generator_measurable φ hφ) t)

end PlanarCoefficientField
namespace OriginalLSVCoefficientValues

/-- Stopping the original Borel-generator martingale needs only its
already available occupation integrability. No bounded generator, initial
coordinate moment or exceptional-path continuity is imposed. -/
theorem planar_borel_generator_stopped_martingale
    (d:OriginalLSVCoefficientValues) (hT:0<d.T)
    (c:PlanarCoefficientField) (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hi:Integrable (c.generator φ) ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (hM:Martingale (c.pathGeneratorCompensated φ d.T hT.le)
      (planarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))) (R:ℝ) :
    Martingale (fun t u=>c.pathGeneratorCompensated φ d.T hT.le
      (min t (planarPathExit d.T hT.le R u)) u)
      (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
        (planarNaturalPathFiltration d.T)) (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) :=
  d.ae_continuous_martingale_stopped hT (P:Measure _) (planarNaturalPathFiltration d.T)
    _ hM (c.pathGeneratorCompensated_continuous_time_of_occupation φ hφ d.T hT.le P hi)
      (planarPathExit d.T hT.le R) (planarPathExit_isStoppingTime d.T hT.le R)
        (c.stoppedGeneratorCompensated_measurable φ hφ d.T hT.le R)

end OriginalLSVCoefficientValues
end
end LSV
