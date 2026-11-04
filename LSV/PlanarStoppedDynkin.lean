import LSV.PlanarPathGeneratorProcess
import LSV.LocalizedOptionalExpectation
import LSV.LocalizedStoppedBracketDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Optional stopping for the actual compact-test generator martingale.
The dominating constant is obtained from the bounded test and generator;
no moment of either coordinate of the initial law is required. -/
theorem planar_generator_optional_zero
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (c : PlanarCoefficientField) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (A K : ℝ) (hK : 0≤K) (hA : ∀z,|φ z|≤A)
    (hb : ∀ᵐs∂volume,∀z,‖c.generator φ (s,z)‖≤K)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hM : Martingale (c.pathGeneratorCompensated φ d.T hT.le)
      (planarNaturalPathFiltration d.T) (P:Measure _))
    (τ : C(Icc (0:ℝ) d.T,ℝ×ℝ)→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime (planarNaturalPathFiltration d.T)
      (fun f=>(τ f:WithTop (Icc (0:ℝ) d.T)))) :
    Integrable (fun f=>c.pathGeneratorCompensated φ d.T hT.le (τ f) f) (P:Measure _) ∧
      (∫f,c.pathGeneratorCompensated φ d.T hT.le (τ f) f ∂(P:Measure _))=0 := by
  obtain ⟨hi,he⟩:=d.continuous_martingale_optional_expectation hT (P:Measure _)
    (planarNaturalPathFiltration d.T) _ hM
    (c.pathGeneratorCompensated_continuous_time φ hφ K hK hb d.T hT.le)
    (fun _=>2*A+d.T*K) (integrable_const _)
    (ae_of_all _ (fun f t=>c.pathGeneratorCompensated_bound φ A K hK hA hb d.T hT.le t f)) τ hτ
  have he0:=hM.setIntegral_eq
    (show (⟨0,le_rfl,hT.le⟩:Icc (0:ℝ) d.T)≤⟨d.T,hT.le,le_rfl⟩ from hT.le)
    MeasurableSet.univ
  simp only [setIntegral_univ,c.pathGeneratorCompensated_zero,integral_zero] at he0
  exact ⟨hi,he.trans he0.symm⟩

/-- Dynkin's identity at a bounded stopping time, for the same canonical
law that carries the generator martingale. The primitive is evaluated at
the stopping time itself; the occupation measure is identified separately. -/
theorem planar_stopped_dynkin
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (c : PlanarCoefficientField) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (A K : ℝ) (hK : 0≤K) (hA : ∀z,|φ z|≤A)
    (hb : ∀ᵐs∂volume,∀z,‖c.generator φ (s,z)‖≤K)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hM : Martingale (c.pathGeneratorCompensated φ d.T hT.le)
      (planarNaturalPathFiltration d.T) (P:Measure _))
    (τ : C(Icc (0:ℝ) d.T,ℝ×ℝ)→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime (planarNaturalPathFiltration d.T)
      (fun f=>(τ f:WithTop (Icc (0:ℝ) d.T)))) :
    Integrable (fun f=>planarPathCoefficientIntegral (c.generator φ) d.T hT.le (τ f) f)
      (P:Measure _) ∧
    (∫f:C(Icc (0:ℝ) d.T,ℝ×ℝ),φ (f (τ f)) ∂(P:Measure _))=
      (∫f:C(Icc (0:ℝ) d.T,ℝ×ℝ),φ (f ⟨0,le_rfl,hT.le⟩) ∂(P:Measure _))+
        ∫f,planarPathCoefficientIntegral (c.generator φ) d.T hT.le (τ f) f ∂(P:Measure _) := by
  obtain ⟨hi,he⟩:=d.planar_generator_optional_zero hT c φ hφ A K hK hA hb P hM τ hτ
  have hτm:=d.finite_stoppingTime_measurable (planarNaturalPathFiltration d.T) τ hτ
  have hm : Measurable (fun f:C(Icc (0:ℝ) d.T,ℝ×ℝ)=>φ (f (τ f))) := by
    apply hφ.continuous.measurable.comp
    have he : Continuous (fun w:C(Icc (0:ℝ) d.T,ℝ×ℝ)×Icc (0:ℝ) d.T=>w.1 w.2) := by fun_prop
    exact he.measurable.comp (measurable_id.prodMk hτm)
  have hiτ : Integrable (fun f:C(Icc (0:ℝ) d.T,ℝ×ℝ)=>φ (f (τ f))) (P:Measure _) :=
    (integrable_const A).mono' hm.aestronglyMeasurable (ae_of_all _ (fun f=>hA _))
  have hi0 : Integrable (fun f:C(Icc (0:ℝ) d.T,ℝ×ℝ)=>φ (f ⟨0,le_rfl,hT.le⟩)) (P:Measure _) :=
    (integrable_const A).mono' (hφ.continuous.measurable.comp
      (ContinuousMap.measurable_eval _)).aestronglyMeasurable (ae_of_all _ (fun f=>hA _))
  have hip : Integrable (fun f=>planarPathCoefficientIntegral (c.generator φ) d.T hT.le (τ f) f)
      (P:Measure _) := by
    convert (hiτ.sub hi0).sub hi using 1
    ext f
    simp only [Pi.sub_apply,PlanarCoefficientField.pathGeneratorCompensated]
    ring
  refine ⟨hip,?_⟩
  change (∫f,(φ (f (τ f))-φ (f ⟨0,le_rfl,hT.le⟩))-
    planarPathCoefficientIntegral (c.generator φ) d.T hT.le (τ f) f ∂(P:Measure _))=0 at he
  have hid : Integrable (fun f:C(Icc (0:ℝ) d.T,ℝ×ℝ)=>φ (f (τ f))-φ (f ⟨0,le_rfl,hT.le⟩))
      (P:Measure _) := hiτ.sub hi0
  rw [integral_sub hid hip,integral_sub hiτ hi0] at he
  linarith

end OriginalLSVCoefficientValues
end
end LSV
