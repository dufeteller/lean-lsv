import LSV.SpatialAdjointJetExpansion

open MeasureTheory Set
open scoped ContDiff BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

theorem spatialDirectionalPartial_const_mul (v : ℝ×ℝ) (c : ℝ)
    (f : ℝ×ℝ→ℝ) (hf : Differentiable ℝ f) :
    spatialDirectionalPartial v (fun z=>c*f z)=fun z=>c*spatialDirectionalPartial v f z := by
  funext z
  change (fderiv ℝ (c • f) z) v=c*(fderiv ℝ f z) v
  rw [fderiv_const_smul (hf z) c]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem spatialDirectionalPartial_twice_add (v w : ℝ×ℝ) (f g : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    spatialDirectionalPartial w (spatialDirectionalPartial v (fun z=>f z+g z))=
      fun z=>spatialDirectionalPartial w (spatialDirectionalPartial v f) z+
        spatialDirectionalPartial w (spatialDirectionalPartial v g) z := by
  rw [spatialDirectionalPartial_add v f g (hf.differentiable (by norm_num))
    (hg.differentiable (by norm_num))]
  exact spatialDirectionalPartial_add w _ _
    ((spatialDirectionalPartial_contDiff_one v f hf).differentiable (by norm_num))
    ((spatialDirectionalPartial_contDiff_one v g hg).differentiable (by norm_num))

theorem spatialDirectionalPartial_twice_const_mul (v w : ℝ×ℝ) (c : ℝ)
    (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ 2 f) :
    spatialDirectionalPartial w (spatialDirectionalPartial v (fun z=>c*f z))=
      fun z=>c*spatialDirectionalPartial w (spatialDirectionalPartial v f) z := by
  rw [spatialDirectionalPartial_const_mul v c f (hf.differentiable (by norm_num))]
  exact spatialDirectionalPartial_const_mul w c _
    ((spatialDirectionalPartial_contDiff_one v f hf).differentiable (by norm_num))

/-- Linearity of all six genuine jets requires only C2, including the
mixed second derivative. -/
theorem spatialTestJet_c2_add (f g : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (i : Fin 6) (z : ℝ×ℝ) :
    spatialTestJet (fun z=>f z+g z) i z=spatialTestJet f i z+spatialTestJet g i z := by
  have hfd:=hf.differentiable (by norm_num)
  have hgd:=hg.differentiable (by norm_num)
  fin_cases i
  · rfl
  · exact congrFun (spatialDirectionalPartial_add (1,0) f g hfd hgd) z
  · exact congrFun (spatialDirectionalPartial_add (0,1) f g hfd hgd) z
  · exact congrFun (spatialDirectionalPartial_twice_add (1,0) (1,0) f g hf hg) z
  · exact congrFun (spatialDirectionalPartial_twice_add (1,0) (0,1) f g hf hg) z
  · exact congrFun (spatialDirectionalPartial_twice_add (0,1) (0,1) f g hf hg) z

theorem spatialTestJet_c2_const_mul (c : ℝ) (f : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (i : Fin 6) (z : ℝ×ℝ) :
    spatialTestJet (fun z=>c*f z) i z=c*spatialTestJet f i z := by
  have hfd:=hf.differentiable (by norm_num)
  fin_cases i
  · rfl
  · exact congrFun (spatialDirectionalPartial_const_mul (1,0) c f hfd) z
  · exact congrFun (spatialDirectionalPartial_const_mul (0,1) c f hfd) z
  · exact congrFun (spatialDirectionalPartial_twice_const_mul (1,0) (1,0) c f hf) z
  · exact congrFun (spatialDirectionalPartial_twice_const_mul (1,0) (0,1) c f hf) z
  · exact congrFun (spatialDirectionalPartial_twice_const_mul (0,1) (0,1) c f hf) z

end
end LSV
