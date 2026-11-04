import LSV.LocalizedVariableBracketCompensatorConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Cumulative weighted fields converge in L¹ for a signed integrable
weight. This controls mixed compensators as well as nonnegative energies. -/
theorem bounded_fields_weighted_primitive_L1
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SFinite μ]
    (ν:Measure ℝ) [SFinite ν] (Fn:ℕ→ℝ→Ω→ℝ) (F:ℝ→Ω→ℝ)
    (hm:∀n,Measurable (fun w:ℝ×Ω=>Fn n w.1 w.2))
    (hF:Measurable (fun w:ℝ×Ω=>F w.1 w.2))
    (C:ℝ) (hb:∀n s ω,|Fn n s ω|≤C) (hbF:∀s ω,|F s ω|≤C)
    (θ:ℝ→Ω→ℝ) (hθm:Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθ:Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod ν))
    (hc:∀ω,∀ᵐs∂ν,Tendsto (fun n=>Fn n s ω) atTop (𝓝 (F s ω))) :
    Tendsto (fun n=>∫ω,|(∫s,Fn n s ω*θ s ω ∂ν)-(∫s,F s ω*θ s ω ∂ν)| ∂μ) atTop (𝓝 0) := by
  have hf:Integrable (fun w:Ω×ℝ=>F w.2 w.1*θ w.2 w.1) (μ.prod ν):=
    hθ.bdd_mul (hF.comp measurable_swap).aestronglyMeasurable
      (ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using hbF w.2 w.1))
  have hn n:Integrable (fun w:Ω×ℝ=>Fn n w.2 w.1*θ w.2 w.1) (μ.prod ν):=
    hθ.bdd_mul ((hm n).comp measurable_swap).aestronglyMeasurable
      (ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using hb n w.2 w.1))
  let E:=fun n (w:Ω×ℝ)=>|(Fn n w.2 w.1-F w.2 w.1)*θ w.2 w.1|
  have hemeas n:Measurable (E n):=
    ((((hm n).comp measurable_swap).sub (hF.comp measurable_swap)).mul
      (hθm.comp measurable_swap)).norm
  have hei n:Integrable (E n) (μ.prod ν):=by
    convert ((hn n).sub hf).abs using 1
    funext w
    simp only [E,Pi.sub_apply,sub_mul]
  have hdom n:∀ᵐw∂μ.prod ν,‖E n w‖≤2*C*|θ w.2 w.1| := by
    apply ae_of_all
    intro w
    change |(|(Fn n w.2 w.1-F w.2 w.1)*θ w.2 w.1|)|≤_
    rw [abs_abs,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_sub _ _).trans (by linarith [hb n w.2 w.1,hbF w.2 w.1])
  have hcprod:∀ᵐw∂μ.prod ν,Tendsto (fun n=>Fn n w.2 w.1) atTop (𝓝 (F w.2 w.1)):=
    (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun
      (fun n=>(hm n).comp measurable_swap) (hF.comp measurable_swap))).mpr (ae_of_all _ hc)
  have hclim:∀ᵐw∂μ.prod ν,Tendsto (fun n=>E n w) atTop (𝓝 0) := by
    filter_upwards [hcprod] with w hw
    have hh:=((hw.sub_const (F w.2 w.1)).mul_const (θ w.2 w.1)).abs
    simpa only [sub_self,zero_mul,abs_zero] using hh
  have hl:=tendsto_integral_of_dominated_convergence (μ:=μ.prod ν)
    (F:=E) (f:=fun _=>(0:ℝ)) (fun w=>2*C*|θ w.2 w.1|)
    (fun n=>(hemeas n).aestronglyMeasurable) (hθ.abs.const_mul _) hdom hclim
  simp only [integral_zero] at hl
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>abs_nonneg _)) _ hl
  intro n
  rw [integral_prod _ (hei n)]
  apply integral_mono_ae ((hn n).integral_prod_left.sub hf.integral_prod_left).abs
    (hei n).integral_prod_left
  filter_upwards [(hn n).prod_right_ae,hf.prod_right_ae] with ω hnω hfω
  change |(∫s,Fn n s ω*θ s ω ∂ν)-(∫s,F s ω*θ s ω ∂ν)|≤_
  rw [←integral_sub hnω hfω]
  simpa only [Real.norm_eq_abs,E,sub_mul] using
    (norm_integral_le_integral_norm (fun s=>Fn n s ω*θ s ω-F s ω*θ s ω) (μ:=ν))

end
end LSV
