import LSV.GaussianInitialMixtureBounds

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Exponential tilting of the genuine Gaussian envelope. The initial
position is retained, so no stronger moment of its law is needed. -/
theorem gaussianHeatKernel_exp_tilt (v r x y : ℝ) (hv : 0<v) :
    Real.exp (r*y)*gaussianHeatKernel v (x-y)=
      Real.exp (r*x+v*r^2/2)*gaussianHeatKernel v (y-(x+v*r)) := by
  have he : r*y-((x-y)^2)/(2*v)=
      (r*x+v*r^2/2)-((y-(x+v*r))^2)/(2*v) := by
    field_simp
    <;> ring
  unfold gaussianHeatKernel
  rw [mul_left_comm (Real.exp (r*y)),mul_left_comm (Real.exp (r*x+v*r^2/2)),
    ←Real.exp_add,←Real.exp_add]
  congr 2
  simpa only [sub_eq_add_neg,neg_div] using he

theorem gaussianHeatKernel_exp_integral (v r x : ℝ) (hv : 0<v) :
    Integrable (fun y=>Real.exp (r*y)*gaussianHeatKernel v (x-y)) ∧
    (∫y,Real.exp (r*y)*gaussianHeatKernel v (x-y))=Real.exp (r*x+v*r^2/2) := by
  simp_rw [gaussianHeatKernel_exp_tilt v r x _ hv]
  refine ⟨((gaussianHeatKernel_integrable v hv).comp_sub_right (x+v*r)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub_right_eq_self,gaussianHeatKernel_integral v hv,mul_one]

/-- Exact exponential moment of a Gaussian mixture. Only the SAME
exponential moment of the initial measure is required. -/
theorem gaussianInitialMixture_exp_integral
    (μ : ProbabilityMeasure ℝ) (v r : ℝ) (hv : 0<v)
    (hi : Integrable (fun x=>Real.exp (r*x)) (μ:Measure ℝ)) :
    Integrable (fun y=>Real.exp (r*y)*(∫x,gaussianHeatKernel v (x-y) ∂(μ:Measure ℝ))) ∧
    (∫y,Real.exp (r*y)*(∫x,gaussianHeatKernel v (x-y) ∂(μ:Measure ℝ)))=
      Real.exp (v*r^2/2)*(∫x,Real.exp (r*x) ∂(μ:Measure ℝ)) := by
  let F : ℝ×ℝ→ℝ := fun z=>Real.exp (r*z.2)*gaussianHeatKernel v (z.1-z.2)
  have hm : Measurable F := by unfold F gaussianHeatKernel; fun_prop
  have hF : Integrable F ((μ:Measure ℝ).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x=>(gaussianHeatKernel_exp_integral v r x hv).1),?_⟩
    have he (x : ℝ) : (∫y,‖F (x,y)‖)=Real.exp (r*x+v*r^2/2) := by
      simp only [F,Real.norm_eq_abs,abs_of_pos (mul_pos (Real.exp_pos _) (gaussianHeatKernel_pos _ _ hv))]
      exact (gaussianHeatKernel_exp_integral v r x hv).2
    simp_rw [he,Real.exp_add]
    exact hi.mul_const _
  have hid := hF.integral_prod_right
  have he (y : ℝ) : (∫x,F (x,y) ∂(μ:Measure ℝ))=
      Real.exp (r*y)*(∫x,gaussianHeatKernel v (x-y) ∂(μ:Measure ℝ)) := by
    dsimp only [F]
    rw [integral_const_mul]
  refine ⟨hid.congr (ae_of_all _ he),?_⟩
  simp_rw [←he]
  rw [←integral_integral_swap hF]
  simp only [F,(gaussianHeatKernel_exp_integral v r _ hv).2,Real.exp_add,integral_mul_const]
  ring

end
end LSV
