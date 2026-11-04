import LSV.ScalarResolventEnergyTrace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Primitive of the Green pairing on either side of its corner. -/
theorem scalarResolvent_exponential_primitive
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (s : ℝ) (hs : s^2 = 1) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (s*y)/2 * (s*φ y - deriv φ y))
      (Real.exp (s*x)/2 * (φ x - deriv (deriv φ) x)) x := by
  have hφ₁ : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hE := (((hasDerivAt_id x).const_mul s).exp).div_const 2
  have hD := hE.mul (((hφ.differentiable (by simp) x).hasDerivAt.const_mul s).sub
    (hφ₁.differentiable (by simp) x).hasDerivAt)
  convert hD using 1
  · rfl
  · dsimp
    ring_nf
    rw [hs]
    ring

/-- The exponential primitive gives the exact boundary terms. This is
ordinary calculus on a closed interval, before treating the kernel corner. -/
theorem scalarResolvent_exponential_interval
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (s : ℝ) (hs : s^2 = 1) (a b : ℝ) :
    (∫ x in a..b, Real.exp (s*x)/2 * (φ x - deriv (deriv φ) x)) =
      Real.exp (s*b)/2 * (s*φ b - deriv φ b) -
      Real.exp (s*a)/2 * (s*φ a - deriv φ a) := by
  have hφ₁ : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hφ₂ : ContDiff ℝ ∞ (deriv (deriv φ)) := hφ₁.deriv'
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => scalarResolvent_exponential_primitive φ hφ s hs x)
  exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const 2).mul
    (hφ.continuous.sub hφ₂.continuous)).intervalIntegrable _ _

/-- Distributional fundamental-solution identity at the corner. The two
one-sided derivative boundary terms sum to φ(0); no derivative at the
corner itself is assumed. -/
theorem scalarResolventKernel_green_zero
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, scalarResolventKernel x * (φ x - deriv (deriv φ) x)) = φ 0 := by
  have hφ₁ : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hφ₂ : ContDiff ℝ ∞ (deriv (deriv φ)) := hφ₁.deriv'
  obtain ⟨R, hR, hb⟩ := hk.isBounded.exists_pos_norm_lt
  have hn (x : ℝ) (hx : R ≤ |x|) : x ∉ tsupport φ := by
    intro hm
    have hh := hb x hm
    rw [Real.norm_eq_abs] at hh
    exact (not_lt_of_ge hx) hh
  have hz (x : ℝ) (hx : R ≤ |x|) :
      φ x = 0 ∧ deriv φ x = 0 ∧ deriv (deriv φ) x = 0 := by
    refine ⟨image_eq_zero_of_notMem_tsupport (hn x hx), deriv_of_notMem_tsupport (hn x hx), ?_⟩
    exact deriv_of_notMem_tsupport (fun hh => hn x hx (tsupport_deriv_subset hh))
  let g := fun x => scalarResolventKernel x * (φ x - deriv (deriv φ) x)
  have hg : Continuous g := scalarResolventKernel_continuous.mul (hφ.continuous.sub hφ₂.continuous)
  have hs : Function.support g ⊆ Ioc (-R) R := by
    intro x hx
    by_contra hnmem
    have hab : R ≤ |x| := by
      by_contra hh
      have hab := abs_lt.mp (lt_of_not_ge hh)
      exact hnmem ⟨hab.1, hab.2.le⟩
    have hzz := hz x hab
    exact hx (by simp [g, hzz.1, hzz.2.2])
  have hm := hz (-R) (by rw [abs_neg, abs_of_pos hR])
  have hp := hz R (by rw [abs_of_pos hR])
  have hleft : (∫ x in (-R)..0, g x) = (φ 0 - deriv φ 0)/2 := by
    have he := scalarResolvent_exponential_interval φ hφ 1 (by norm_num) (-R) 0
    have hc : (∫ x in (-R)..0, g x) =
        ∫ x in (-R)..0, Real.exp (1*x)/2 * (φ x - deriv (deriv φ) x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith : -R ≤ (0:ℝ))] at hx
      simp only [g, scalarResolventKernel, abs_of_nonpos hx.2, neg_neg, one_mul]
    rw [hc, he]
    simp only [mul_zero, Real.exp_zero, one_mul, hm.1, hm.2.1, sub_self, mul_zero, sub_zero]
    ring
  have hright : (∫ x in 0..R, g x) = (φ 0 + deriv φ 0)/2 := by
    have he := scalarResolvent_exponential_interval φ hφ (-1) (by norm_num) 0 R
    have hc : (∫ x in 0..R, g x) =
        ∫ x in 0..R, Real.exp ((-1)*x)/2 * (φ x - deriv (deriv φ) x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hR.le] at hx
      simp only [g, scalarResolventKernel, abs_of_nonneg hx.1, neg_one_mul]
    rw [hc, he]
    simp only [mul_zero, Real.exp_zero, hp.1, hp.2.1, sub_self, mul_zero, zero_sub, neg_one_mul]
    ring
  change (∫ x, g x) = φ 0
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-R) 0)
      (hg.intervalIntegrable 0 R), hleft, hright]
  ring

/-- Translation of the Green identity to every source location. -/
theorem scalarResolventKernel_green
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (y : ℝ) :
    (∫ x, scalarResolventKernel (x-y) * (φ x - deriv (deriv φ) x)) = φ y := by
  let ψ := fun x => φ (x+y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hkψ : HasCompactSupport ψ := hk.comp_homeomorph (Homeomorph.addRight y)
  have hD : deriv ψ = fun x => deriv φ (x+y) := funext (deriv_comp_add_const φ y)
  have hDD : deriv (deriv ψ) = fun x => deriv (deriv φ) (x+y) := by
    rw [hD]
    exact funext (deriv_comp_add_const (deriv φ) y)
  have hh := scalarResolventKernel_green_zero ψ hψ hkψ
  rw [hDD] at hh
  change (∫ x, scalarResolventKernel x * (φ (x+y) - deriv (deriv φ) (x+y))) = φ (0+y) at hh
  rw [zero_add] at hh
  rw [← integral_add_right_eq_self (fun x => scalarResolventKernel (x-y) *
    (φ x - deriv (deriv φ) x)) y]
  simpa only [add_sub_cancel_right] using hh

end
end LSV
