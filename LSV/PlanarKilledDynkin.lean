import LSV.PlanarKilledOccupation
import LSV.PlanarStoppedDynkin

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Dynkin's formula for the actual killed marginal and its actual
occupation measure. Both are constructed from the same continuous-path
law; the formula is proved by optional stopping, not assumed as a weak
equation for an auxiliary subprobability curve. -/
theorem planar_killed_dynkin
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (c : PlanarCoefficientField) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (A K : ℝ) (hK : 0≤K) (hA : ∀z,|φ z|≤A)
    (hb : ∀ᵐs∂volume,∀z,‖c.generator φ (s,z)‖≤K)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hM : Martingale (c.pathGeneratorCompensated φ d.T hT.le)
      (planarNaturalPathFiltration d.T) (P:Measure _))
    (R : ℝ) (hzero : ∀z,R≤‖z‖→φ z=0) (t : Icc (0:ℝ) d.T) :
    (∫z,φ z ∂planarKilledLaw d.T P R t)=
      (∫z,φ z ∂(planarPathMarginal d.T hT.le P 0:Measure (ℝ×ℝ)))+
        ∫w,c.generator φ w ∂planarKilledOccupation d.T hT.le P R t := by
  let τ := fun f:C(Icc (0:ℝ) d.T,ℝ×ℝ)=>min t (planarPathExit d.T hT.le R f)
  have hτ : IsStoppingTime (planarNaturalPathFiltration d.T)
      (fun f=>(τ f:WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [τ,WithTop.coe_min,min_comm] using
      (planarPathExit_isStoppingTime d.T hT.le R).min_const t
  have he:=(d.planar_stopped_dynkin hT c φ hφ A K hK hA hb P hM τ hτ).2
  rw [planarKilledLaw_integral d.T P R t φ hφ.continuous.measurable,
    planarKilledOccupation_integral d.T hT.le P R t (c.generator φ)
      (c.generator_measurable φ hφ) K hb]
  have hz : scalarTimeClamp d.T hT.le 0=⟨0,le_rfl,hT.le⟩ :=
    Subtype.ext (scalarTimeClamp_value d.T hT.le 0 ⟨le_rfl,hT.le⟩)
  rw [planarPathMarginal_integral d.T hT.le P 0 φ hφ.continuous.stronglyMeasurable,hz]
  have hleft : (∫f,{g | PlanarPathAlive R t g}.indicator (fun g=>φ (g t)) f ∂(P:Measure _))=
      ∫f:C(Icc (0:ℝ) d.T,ℝ×ℝ),φ (f (τ f)) ∂(P:Measure _) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun f=>(planarPathExit_test_identity d.T hT.le R φ hzero t f).symm)
  exact hleft.trans he

end OriginalLSVCoefficientValues
end
end LSV
