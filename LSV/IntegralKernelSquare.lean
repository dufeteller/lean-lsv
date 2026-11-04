import LSV.Core
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Schur's square estimate on finite measures. All integrability conclusions
are derived from the input L2 budget and a bounded continuous kernel. The row
and column constants, rather than the pointwise kernel bound, control the norm. -/
theorem bounded_kernel_square_estimate (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ℝ × ℝ → ℝ) (hH : Continuous H) (B C : ℝ)
    (hB : ∀ w, |H w|≤B) (hC : 0≤C)
    (hrow : ∀ x, (∫ y, |H (x,y)| ∂ν)≤C)
    (hcol : ∀ y, (∫ x, |H (x,y)| ∂μ)≤C)
    (f : ℝ → ℝ) (hf : Integrable f ν) (hs : Integrable (fun y => (f y)^2) ν) :
    Integrable (fun x => (∫ y, H (x,y)*f y ∂ν)^2) μ ∧
      (∫ x, (∫ y, H (x,y)*f y ∂ν)^2 ∂μ)≤C^2*(∫ y, (f y)^2 ∂ν) := by
  have hp : Integrable (fun w : ℝ × ℝ => H w*f w.2) (μ.prod ν) := by
    simpa only [mul_comm] using (hf.comp_snd μ).mul_bdd hH.aestronglyMeasurable
      (ae_of_all _ (fun w => by simpa only [Real.norm_eq_abs] using hB w))
  have hsq : Integrable (fun w : ℝ × ℝ => |H w| *(f w.2)^2) (μ.prod ν) := by
    simpa only [mul_comm] using (hs.comp_snd μ).mul_bdd hH.abs.aestronglyMeasurable
      (ae_of_all _ (fun w => by simpa only [Real.norm_eq_abs,abs_abs] using hB w))
  have hxs (x : ℝ) : Continuous (fun y => H (x,y)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  have hbound (x : ℝ) : ∀ᵐ y ∂ν, ‖|H (x,y)|‖≤B :=
    ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs,abs_abs] using hB (x,y))
  have hwi (x : ℝ) : Integrable (fun y => |H (x,y)|) ν :=
    (integrable_const B).mono' (hxs x).abs.aestronglyMeasurable (hbound x)
  have hsqx (x : ℝ) : Integrable (fun y => |H (x,y)| *(f y)^2) ν := by
    simpa only [mul_comm] using hs.mul_bdd (hxs x).abs.aestronglyMeasurable (hbound x)
  have hfx (x : ℝ) : Integrable (fun y => |H (x,y)| *|f y|) ν := by
    simpa only [mul_comm] using hf.abs.mul_bdd (hxs x).abs.aestronglyMeasurable (hbound x)
  have hpoint (x : ℝ) : (∫ y, H (x,y)*f y ∂ν)^2≤C*(∫ y, |H (x,y)| *(f y)^2 ∂ν) := by
    have hh := weighted_cauchy_schwarz (μ := ν) (fun y => |H (x,y)|)
      (fun _ => (1:ℝ)) (fun y => |f y|) (ae_of_all _ (fun _ => abs_nonneg _))
      (by simpa using hwi x) (by simpa using hfx x)
      (by simpa only [sq_abs] using hsqx x)
    simp only [one_pow,mul_one,sq_abs] at hh
    have hab : |∫ y, H (x,y)*f y ∂ν|≤∫ y, |H (x,y)| *|f y| ∂ν := by
      simpa only [Real.norm_eq_abs,abs_mul] using norm_integral_le_integral_norm (fun y => H (x,y)*f y)
    have hn : 0≤∫ y, |H (x,y)| *(f y)^2 ∂ν :=
      integral_nonneg (fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have ha : 0≤∫ y, |H (x,y)| *|f y| ∂ν := integral_nonneg (fun y => by positivity)
    have hb := mul_le_mul_of_nonneg_right (hrow x) hn
    have hss := mul_self_le_mul_self (abs_nonneg _) hab
    nlinarith [sq_abs (∫ y, H (x,y)*f y ∂ν)]
  have hout : Integrable (fun x => (∫ y, H (x,y)*f y ∂ν)^2) μ :=
    (hsq.integral_prod_left.const_mul C).mono' (hp.integral_prod_left.aestronglyMeasurable.pow 2)
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using hpoint x))
  refine ⟨hout,?_⟩
  have hfirst := integral_mono_ae hout (hsq.integral_prod_left.const_mul C) (ae_of_all _ hpoint)
  rw [integral_const_mul,integral_integral_swap hsq] at hfirst
  have hlast : (∫ y, (∫ x, |H (x,y)| *(f y)^2 ∂μ) ∂ν)≤C*(∫ y, (f y)^2 ∂ν) := by
    have hb := integral_mono_ae hsq.integral_prod_right (hs.const_mul C)
      (ae_of_all _ (fun y => by
        dsimp only
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)))
    simpa only [integral_const_mul] using hb
  exact hfirst.trans ((mul_le_mul_of_nonneg_left hlast hC).trans_eq (by ring))

end
end LSV
