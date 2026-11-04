import LSV.SpaceTimeCoefficientExtension

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- All smooth compact space-time tests, as a linear test space. No
separability or time regularity of the density is imposed. -/
def smoothCompactSpaceTimeTests : Submodule ℝ ((ℝ×(ℝ×ℝ))→ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.intro isCompact_empty (fun _ _=>rfl)⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' a φ hφ := ⟨contDiff_const.smul hφ.1,by
    convert hφ.2.smul_left (f:=fun _=>a) using 1⟩

instance : CoeFun smoothCompactSpaceTimeTests (fun _=>(ℝ×(ℝ×ℝ))→ℝ):=⟨fun φ=>φ.val⟩

def spaceTimeTestValue : smoothCompactSpaceTimeTests →ₗ[ℝ] ((ℝ×(ℝ×ℝ))→ℝ):=
  smoothCompactSpaceTimeTests.subtype

def spaceTimeTestSpatialDerivative (v : ℝ×ℝ) :
    smoothCompactSpaceTimeTests →ₗ[ℝ] ((ℝ×(ℝ×ℝ))→ℝ) where
  toFun φ w := fderiv ℝ (φ : (ℝ×(ℝ×ℝ))→ℝ) w (0,v)
  map_add' φ ψ := by
    ext w
    exact congrArg (fun A : (ℝ×(ℝ×ℝ))→L[ℝ]ℝ=>A (0,v))
      (fderiv_add (φ.property.1.differentiable (by simp) w)
        (ψ.property.1.differentiable (by simp) w))
  map_smul' a φ := by
    ext w
    exact congrArg (fun A : (ℝ×(ℝ×ℝ))→L[ℝ]ℝ=>A (0,v))
      (fderiv_const_smul (φ.property.1.differentiable (by simp) w) a)

theorem spaceTimeTestSpatialDerivative_smooth (v : ℝ×ℝ)
    (φ : smoothCompactSpaceTimeTests) : ContDiff ℝ ∞ (spaceTimeTestSpatialDerivative v φ) :=
  (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const

theorem spaceTimeTestSpatialDerivative_compact (v : ℝ×ℝ)
    (φ : smoothCompactSpaceTimeTests) : HasCompactSupport (spaceTimeTestSpatialDerivative v φ) :=
  φ.property.2.fderiv_apply ℝ (0,v)

theorem spaceTimeTest_slice_translate_derivative (φ : smoothCompactSpaceTimeTests)
    (t : ℝ) (z c v : ℝ×ℝ) :
    fderiv ℝ (fun u : ℝ×ℝ=>φ (t,u-c)) z v=
      spaceTimeTestSpatialDerivative v φ (t,z-c) := by
  have hd := (φ.property.1.differentiable (by simp) (t,z-c)).hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜:=ℝ) t z).prodMk ((hasFDerivAt_id z).sub_const c))
  have he:=congrArg (fun A : (ℝ×ℝ)→L[ℝ]ℝ=>A v) hd.fderiv
  exact he

end
end LSV
