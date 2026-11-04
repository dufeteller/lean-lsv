import LSV.Classical.RectangleWeakCutoff

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
local instance : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

theorem smooth_directional_derivative_translate (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ ∞ f)
    (c z v : ℝ×ℝ) :
    fderiv ℝ (fun u=>f (u+c)) z v=fderiv ℝ f (z+c) v := by
  have hd:=(hf.differentiable (by simp) (z+c)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const c)
  have hh:=congrArg (fun A : (ℝ×ℝ)→L[ℝ]ℝ=>A v) hd.fderiv
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using hh

/-- Translation preserves the genuine weak derivative identity against
all compact tests, with the same direction and no boundary term. -/
theorem weak_global_derivative_translate (p D : ℝ×ℝ→ℝ) (v c : ℝ×ℝ)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hw : ∀ φ : smoothCompactTests,(∫ z,D z*φ z ∂volume)=
      -(∫ z,p z*smoothTestDerivative v φ z ∂volume)) :
    Integrable (fun z=>p (z+c)) volume ∧ Integrable (fun z=>D (z+c)) volume ∧
    ∀ φ : smoothCompactTests,(∫ z,D (z+c)*φ z ∂volume)=
      -(∫ z,p (z+c)*smoothTestDerivative v φ z ∂volume) := by
  refine ⟨(global_spatial_translation_integrable p hp c).1,
    (global_spatial_translation_integrable D hD c).1,?_⟩
  intro φ
  let ψ : smoothCompactTests:=⟨fun z=>φ (z+ -c),
    φ.property.1.comp (contDiff_id.add contDiff_const),
    φ.property.2.comp_homeomorph (Homeomorph.addRight (-c))⟩
  have hder (z : ℝ×ℝ) : smoothTestDerivative v ψ z=smoothTestDerivative v φ (z+ -c) :=
    smooth_directional_derivative_translate (φ : ℝ×ℝ→ℝ) φ.property.1 (-c) z v
  have hmp:=measurePreserving_add_right (volume : Measure (ℝ×ℝ)) c
  have hemb:=(Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have heD:=hmp.integral_comp hemb (fun z=>D z*ψ z)
  have hep:=hmp.integral_comp hemb (fun z=>p z*smoothTestDerivative v ψ z)
  have heD' : (∫ z,D (z+c)*φ z ∂volume)=∫ z,D z*ψ z ∂volume := by
    simpa only [ψ,add_neg_cancel_right] using heD
  have hep' : (∫ z,p (z+c)*smoothTestDerivative v φ z ∂volume)=
      ∫ z,p z*smoothTestDerivative v ψ z ∂volume := by
    simpa only [hder,add_neg_cancel_right] using hep
  rw [heD',hep']
  exact hw ψ

end
end LSV
