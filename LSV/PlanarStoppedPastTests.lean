import LSV.PlanarPathGeneratorProcess
import LSV.LocalizedContinuousMartingaleStopping
import LSV.PlanarPathExit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- A bounded measurable observation of the past annihilates the
increment of an integrable martingale. -/
theorem martingale_bounded_past_increment_integral_zero
    {Ω ι:Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration ι (inferInstance:MeasurableSpace Ω))
    (M:ι→Ω→ℝ) (hM:Martingale M ℱ μ) (s t:ι) (hst:s≤t)
    (B:Ω→ℝ) (hB:StronglyMeasurable[ℱ s] B)
    (K:ℝ) (hb:∀u,‖B u‖≤K) : (∫u,B u*(M t u-M s u) ∂μ)=0 := by
  have hip (v:ι) : Integrable (fun u=>B u*M v u) μ :=
    (hM.integrable v).bdd_mul (hB.mono (ℱ.le s)).aestronglyMeasurable (ae_of_all _ hb)
  have he : (∫u,B u*M t u ∂μ)=∫u,B u*M s u ∂μ := by
    calc
      _ = ∫u,μ[(fun u=>B u*M t u)|ℱ s] u ∂μ := (integral_condExp (ℱ.le s)).symm
      _ = ∫u,B u*μ[M t|ℱ s] u ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hB (hip t) (hM.integrable t))
      _ = _ := integral_congr_ae ((hM.2 s t hst).mono
        (fun u hu=>congrArg (fun r:ℝ=>B u*r) hu))
  have hfun : (fun u=>B u*(M t u-M s u))=(fun u=>B u*M t u-B u*M s u) := by
    funext u
    ring
  rw [hfun,integral_sub (hip t) (hip s),he,sub_self]

namespace OriginalLSVCoefficientValues

/-- The weighted stopped generator identities needed for the global
martingale passage. The test is measurable at s, not at s∧τ; optional
stopping is applied to the entire process before testing its increment. -/
theorem planar_generator_stopped_past_test_zero
    (d:OriginalLSVCoefficientValues) (hT:0<d.T)
    (c:PlanarCoefficientField) (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ)
    (K:ℝ) (hK:0≤K) (hb:∀ᵐa∂volume,∀z,‖c.generator φ (a,z)‖≤K)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hM:Martingale (c.pathGeneratorCompensated φ d.T hT.le)
      (planarNaturalPathFiltration d.T) (P:Measure _))
    (R:ℝ) (s t:Icc (0:ℝ) d.T) (hst:s≤t)
    (B:C(Icc (0:ℝ) d.T,ℝ×ℝ)→ᵇℝ) (hpast:PlanarPathPast s B) :
    (∫u,B u*(φ (u (min t (planarPathExit d.T hT.le R u)))-
      φ (u (min s (planarPathExit d.T hT.le R u)))-
      planarPathCoefficientIntegral (c.generator φ) d.T hT.le (min t (planarPathExit d.T hT.le R u)) u+
      planarPathCoefficientIntegral (c.generator φ) d.T hT.le (min s (planarPathExit d.T hT.le R u)) u)
        ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))=0 := by
  have hstop := d.continuous_martingale_stopped hT (P:Measure _) (planarNaturalPathFiltration d.T)
    (c.pathGeneratorCompensated φ d.T hT.le) hM
    (fun u=>c.pathGeneratorCompensated_continuous_time φ hφ K hK hb d.T hT.le u)
    (planarPathExit d.T hT.le R) (planarPathExit_isStoppingTime d.T hT.le R)
  have hz := martingale_bounded_past_increment_integral_zero (P:Measure _)
    (planarNaturalPathFiltration d.T) _ hstop s t hst B
    (planarPathPast_stronglyMeasurable s B B.continuous hpast) ‖B‖ B.norm_coe_le_norm
  convert hz using 1
  congr 1
  funext u
  unfold PlanarCoefficientField.pathGeneratorCompensated
  have hcoe (a b:Icc (0:ℝ) d.T) : ((min a b:Icc (0:ℝ) d.T):ℝ)=min (a:ℝ) (b:ℝ) := by
    rcases le_total a b with hab|hba
    · rw [min_eq_left hab,min_eq_left (show (a:ℝ)≤(b:ℝ) from hab)]
    · rw [min_eq_right hba,min_eq_right (show (b:ℝ)≤(a:ℝ) from hba)]
  simp only [hcoe]
  ring

end OriginalLSVCoefficientValues
end
end LSV
