import LSV.GaussianTimeConvolutionSeries
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Coefficients of the integrated half-order correction series. -/
def gaussianTimeCorrectionCoefficient (c : ℝ) (n : ℕ) : ℝ :=
  |c|^(n+1)/Real.Gamma (((n:ℝ)+1)/2+1)

theorem gaussianTimeCorrectionCoefficient_nonneg (c : ℝ) (n : ℕ) :
    0≤gaussianTimeCorrectionCoefficient c n := by
  unfold gaussianTimeCorrectionCoefficient
  exact div_nonneg (pow_nonneg (abs_nonneg _) _)
    (Real.Gamma_pos_of_pos (by positivity)).le

theorem gaussianTimeCorrectionCoefficient_summable (c : ℝ) :
    Summable (gaussianTimeCorrectionCoefficient c) := by
  by_cases hc : c=0
  · subst c
    change Summable (fun n : ℕ=>|0|^(n+1)/Real.Gamma (((n:ℝ)+1)/2+1))
    simpa only [abs_zero,pow_succ,mul_zero,zero_div] using
      (summable_zero : Summable (fun _ : ℕ=>(0:ℝ)))
  have hsum := ((summable_nat_add_iff 2).mpr (gaussianTime_half_series_summable |c| 1 zero_lt_one)).div_const (|c|^2)
  convert hsum using 1
  ext n
  have he : (((n+2:ℕ):ℝ)+1)/2=((n:ℝ)+1)/2+1 := by push_cast;ring
  rw [gaussianTimeCorrectionCoefficient,gaussianTimeKernel,Real.one_rpow,he]
  have hn : n+2+1=(n+1)+2 := by omega
  rw [hn,pow_add]
  field_simp
  simp only [pow_add,pow_succ]
  ring

def gaussianTimeCorrectionBudget (c : ℝ) : ℝ := ∑' n,gaussianTimeCorrectionCoefficient c n

theorem gaussianTimeCorrectionBudget_nonneg (c : ℝ) : 0≤gaussianTimeCorrectionBudget c :=
  tsum_nonneg (gaussianTimeCorrectionCoefficient_nonneg c)

/-- The full integrated correction series is O(sqrt t) at zero. The finite
constant is the proved convergent coefficient series, not an extra bound
on the kernel. This is the quantitative small-time input for a possible
near-diagonal positivity argument. -/
theorem gaussianTimeCorrection_small_time (c t : ℝ) (ht : 0<t) (ht1 : t≤1) :
    Summable (fun n : ℕ=>|c|^(n+1)*gaussianTimeKernel (((n:ℝ)+1)/2+1) t) ∧
    (∑' n : ℕ,|c|^(n+1)*gaussianTimeKernel (((n:ℝ)+1)/2+1) t)≤
      gaussianTimeCorrectionBudget c*Real.sqrt t := by
  have hbound (n : ℕ) :
      ‖|c|^(n+1)*gaussianTimeKernel (((n:ℝ)+1)/2+1) t‖≤
        gaussianTimeCorrectionCoefficient c n*Real.sqrt t := by
    have hα : 0<((n:ℝ)+1)/2 := by positivity
    have hG : 0<Real.Gamma (((n:ℝ)+1)/2+1) := Real.Gamma_pos_of_pos (by positivity)
    rw [gaussianTimeKernel,add_sub_cancel_right,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (div_nonneg (Real.rpow_nonneg ht.le _) hG.le))]
    have hpow : t^(((n:ℝ)+1)/2)≤Real.sqrt t := by
      rw [Real.sqrt_eq_rpow]
      apply Real.rpow_le_rpow_of_exponent_ge ht ht1
      have hn := Nat.cast_nonneg (α:=ℝ) n
      linarith
    have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hG.le) (pow_nonneg (abs_nonneg c) (n+1))
    convert hh using 1 <;> unfold gaussianTimeCorrectionCoefficient <;> ring
  have hmajor := (gaussianTimeCorrectionCoefficient_summable c).mul_right (Real.sqrt t)
  have hs := hmajor.of_norm_bounded hbound
  refine ⟨hs,?_⟩
  have hh := hs.tsum_le_tsum (fun n=>(le_abs_self _).trans (hbound n)) hmajor
  rw [tsum_mul_right] at hh
  exact hh

end
end LSV
