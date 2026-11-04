import LSV.GaussianTimeConvolution
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Gamma denominators make every power series with a positive fixed shift
summable. This will be used for the even and odd parametrical iterates. -/
theorem gaussianTime_gamma_power_summable (c b : ℝ) (hb : 0<b) :
    Summable (fun n : ℕ=>c^n/Real.Gamma ((n:ℝ)+b)) := by
  by_cases hc : c=0
  · subst c
    apply (summable_nat_add_iff 1).mp
    simpa only [pow_succ,zero_mul,mul_zero,zero_div] using (summable_zero : Summable (fun _ : ℕ=>(0:ℝ)))
  have harg (n : ℕ) : 0<(n:ℝ)+b := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) hb
  have hΓ (n : ℕ) : 0<Real.Gamma ((n:ℝ)+b) := Real.Gamma_pos_of_pos (harg n)
  apply summable_of_ratio_test_tendsto_lt_one (l:=0) zero_lt_one
    (Eventually.of_forall (fun n=>div_ne_zero (pow_ne_zero n hc) (ne_of_gt (hΓ n))))
  have hratio (n : ℕ) :
      ‖c^(n+1)/Real.Gamma (((n+1:ℕ):ℝ)+b)‖/‖c^n/Real.Gamma ((n:ℝ)+b)‖=
        |c|/((n:ℝ)+b) := by
    rw [show (((n+1:ℕ):ℝ)+b)=((n:ℝ)+b)+1 by push_cast;ring,
      Real.Gamma_add_one (ne_of_gt (harg n))]
    simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_of_pos (harg n),
      abs_of_pos (hΓ n),pow_succ]
    field_simp
  simp_rw [hratio,div_eq_mul_inv]
  have hn : Tendsto (fun n : ℕ=>(n:ℝ)+b) atTop atTop :=
    tendsto_atTop_add_const_right _ b tendsto_natCast_atTop_atTop
  simpa only [mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp hn).const_mul |c|

/-- Positive integer convolution iterates of the half-order kernel have
summable Gamma budgets at every positive time, for every coefficient size. -/
theorem gaussianTime_half_series_summable (c t : ℝ) (ht : 0<t) :
    Summable (fun n : ℕ=>c^(n+1)*gaussianTimeKernel (((n:ℝ)+1)/2) t) := by
  have hs (b : ℝ) (hb : 0<b) :
      Summable (fun n : ℕ=>(c^2*t)^n/Real.Gamma ((n:ℝ)+b)) :=
    gaussianTime_gamma_power_summable _ b hb
  apply Summable.even_add_odd
  · convert (hs (1/2) (by norm_num)).mul_left (c*t^((1:ℝ)/2-1)) using 1
    ext n
    have he : (((2*n:ℕ):ℝ)+1)/2=(n:ℝ)+(1/2) := by push_cast;ring
    rw [he,gaussianTimeKernel]
    rw [show ((n:ℝ)+(1/2)-1)=(n:ℝ)+((1:ℝ)/2-1) by ring,
      Real.rpow_add ht,Real.rpow_natCast]
    rw [pow_succ,pow_mul,mul_pow]
    ring
  · convert (hs 1 zero_lt_one).mul_left (c^2) using 1
    ext n
    have he : (((2*n+1:ℕ):ℝ)+1)/2=(n:ℝ)+1 := by push_cast;ring
    rw [he,gaussianTimeKernel,add_sub_cancel_right,Real.rpow_natCast]
    rw [show 2*n+1+1=2*n+2 by omega,pow_add,pow_mul,mul_pow]
    ring

/-- Recursive time-convolution majorants; the base is the half-order
singularity and every subsequent term is an actual time integral. -/
def gaussianTimeIterate (c : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t=>c*gaussianTimeKernel (1/2) t
  | n+1 => fun t=>∫ u in 0..t,gaussianTimeIterate c n u*(c*gaussianTimeKernel (1/2) (t-u))

/-- The Gamma formula for every actual iterate, proved by the beta
convolution identity. The index n stands for n+1 factors. -/
theorem gaussianTimeIterate_formula (c t : ℝ) (ht : 0<t) (n : ℕ) :
    gaussianTimeIterate c n t=c^(n+1)*gaussianTimeKernel (((n:ℝ)+1)/2) t := by
  induction n generalizing t with
  | zero => simp only [gaussianTimeIterate,Nat.cast_zero,zero_add,pow_one]
  | succ n ih =>
    have hα : 0<((n:ℝ)+1)/2 := by positivity
    have hconv := (gaussianTimeKernel_convolution (((n:ℝ)+1)/2) (1/2) t hα (by norm_num) ht).2
    change (∫ u in 0..t,gaussianTimeIterate c n u*(c*gaussianTimeKernel (1/2) (t-u)))=_
    have he : (∫ u in 0..t,gaussianTimeIterate c n u*(c*gaussianTimeKernel (1/2) (t-u)))=
        ∫ u in 0..t,c^(n+2)*(gaussianTimeKernel (((n:ℝ)+1)/2) u*gaussianTimeKernel (1/2) (t-u)) := by
      apply intervalIntegral.integral_congr_uIoo
      intro u hu
      rw [uIoo_of_le ht.le] at hu
      dsimp only
      rw [ih u hu.1]
      ring
    rw [he,intervalIntegral.integral_const_mul,hconv]
    congr 2
    push_cast
    ring

/-- Absolute convergence of the actual recursive time-convolution
majorants, with no summability premise. -/
theorem gaussianTimeIterate_summable (c t : ℝ) (ht : 0<t) :
    Summable (fun n=>gaussianTimeIterate c n t) := by
  simpa only [gaussianTimeIterate_formula c t ht] using gaussianTime_half_series_summable c t ht

end
end LSV
