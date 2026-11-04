import LSV.LocalizedVariableBracketPrefix

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- True cumulative weighted squares converge in L1. This is the step which
identifies the quadratic compensator of the stochastic completion, rather than
just its expected terminal energy. -/
theorem bounded_fields_weighted_primitive_square_L1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν]
    (Fn : ℕ→ℝ→Ω→ℝ) (F : ℝ→Ω→ℝ)
    (hm : ∀n,Measurable (fun w:ℝ×Ω=>Fn n w.1 w.2))
    (hF : Measurable (fun w:ℝ×Ω=>F w.1 w.2))
    (C : ℝ) (hb : ∀n s ω,|Fn n s ω|≤C) (hbF : ∀s ω,|F s ω|≤C)
    (θ : ℝ→Ω→ℝ) (hθm : Measurable (fun z:ℝ×Ω=>θ z.1 z.2))
    (hθ : Integrable (fun z:Ω×ℝ=>θ z.2 z.1) (μ.prod ν))
    (hc : ∀ω,∀ᵐs∂ν,Tendsto (fun n=>Fn n s ω) atTop (𝓝 (F s ω))) :
    Tendsto (fun n=>∫ω,|(∫s,(Fn n s ω)^2*θ s ω ∂ν)-
      (∫s,(F s ω)^2*θ s ω ∂ν)| ∂μ) atTop (𝓝 0) := by
  have hisq (G:ℝ→Ω→ℝ) (hG:Measurable (fun z:ℝ×Ω=>G z.1 z.2))
      (hGb:∀s ω,|G s ω|≤C) :
      Integrable (fun z:Ω×ℝ=>(G z.2 z.1)^2*θ z.2 z.1) (μ.prod ν) := by
    apply hθ.bdd_mul ((hG.comp measurable_swap).pow_const 2).aestronglyMeasurable
    refine ae_of_all _ (fun z=>?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (G z.2 z.1)^2≤C^2
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hGb z.2 z.1) 2
  have hn n:=hisq (Fn n) (hm n) (hb n)
  have hf:=hisq F hF hbF
  let E:=fun n (z:Ω×ℝ)=>|((Fn n z.2 z.1)^2-(F z.2 z.1)^2)*θ z.2 z.1|
  have hemeas n : Measurable (E n):=
    ((((hm n).comp measurable_swap).pow_const 2).sub
      ((hF.comp measurable_swap).pow_const 2)).mul (hθm.comp measurable_swap) |>.norm
  have hei n : Integrable (E n) (μ.prod ν):=by
    convert ((hn n).sub hf).abs using 1
    funext z
    simp only [E,Pi.sub_apply,sub_mul]
  have hedom n : ∀ᵐz∂μ.prod ν,‖E n z‖≤2*C^2*|θ z.2 z.1| := by
    refine ae_of_all _ (fun z=>?_)
    have hb1:(Fn n z.2 z.1)^2≤C^2:=by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb n z.2 z.1) 2
    have hb2:(F z.2 z.1)^2≤C^2:=by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbF z.2 z.1) 2
    change |(|((Fn n z.2 z.1)^2-(F z.2 z.1)^2)*θ z.2 z.1|)|≤_
    rw [abs_abs,abs_mul]
    calc
      _≤((Fn n z.2 z.1)^2+(F z.2 z.1)^2)*|θ z.2 z.1|:=by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have hh:=abs_sub ((Fn n z.2 z.1)^2) ((F z.2 z.1)^2)
        rw [abs_of_nonneg (sq_nonneg (Fn n z.2 z.1)),abs_of_nonneg (sq_nonneg (F z.2 z.1))] at hh
        exact hh
      _≤2*C^2*|θ z.2 z.1|:=mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hcprod : ∀ᵐz∂μ.prod ν,Tendsto (fun n=>Fn n z.2 z.1) atTop (𝓝 (F z.2 z.1)) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun
      (fun n=>(hm n).comp measurable_swap) (hF.comp measurable_swap))).mpr (ae_of_all _ hc)
  have hclim : ∀ᵐz∂μ.prod ν,Tendsto (fun n=>E n z) atTop (𝓝 0) := by
    filter_upwards [hcprod] with z hz
    have hh : Tendsto (fun n=>|((Fn n z.2 z.1)^2-(F z.2 z.1)^2)*θ z.2 z.1|) atTop
        (𝓝 (|((F z.2 z.1)^2-(F z.2 z.1)^2)*θ z.2 z.1|)) :=
      (((hz.pow 2).sub_const ((F z.2 z.1)^2)).mul_const (θ z.2 z.1)).abs
    rw [sub_self,zero_mul,abs_zero] at hh
    exact hh
  have hlim:=tendsto_integral_of_dominated_convergence (μ:=μ.prod ν)
    (F:=E) (f:=fun _=>(0:ℝ)) (fun z=>2*C^2*|θ z.2 z.1|)
    (fun n=>(hemeas n).aestronglyMeasurable) (hθ.abs.const_mul _) hedom hclim
  simp only [integral_zero] at hlim
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>abs_nonneg _)) _ hlim
  intro n
  rw [integral_prod _ (hei n)]
  apply integral_mono_ae ((hn n).integral_prod_left.sub hf.integral_prod_left).abs (hei n).integral_prod_left
  filter_upwards [(hn n).prod_right_ae,hf.prod_right_ae] with ω hnω hfω
  change |(∫s,(Fn n s ω)^2*θ s ω ∂ν)-(∫s,(F s ω)^2*θ s ω ∂ν)|≤_
  rw [← integral_sub hnω hfω]
  simpa only [Real.norm_eq_abs,E,sub_mul] using
    (norm_integral_le_integral_norm (fun s=>(Fn n s ω)^2*θ s ω-(F s ω)^2*θ s ω) (μ:=ν))

end
end LSV
