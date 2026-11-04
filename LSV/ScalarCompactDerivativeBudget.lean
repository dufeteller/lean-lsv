import LSV.ScalarCompactKernel

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarBumpDerivativeMoment : ℝ := ∫ z : ℝ, |z| * |deriv (entropyScalarKernel 0) z|

theorem scalarBumpDerivativeMoment_nonnegative : 0≤scalarBumpDerivativeMoment :=
  integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem scalarBumpDerivativeMoment_integrable :
    Integrable (fun z : ℝ => |z| * |deriv (entropyScalarKernel 0) z|) := by
  have hd := (contDiff_infty_iff_deriv.mp (entropyScalarKernel_smooth 0)).2.continuous
  exact (continuous_abs.mul hd.abs).integrable_of_hasCompactSupport
    ((entropyScalarKernel_compact 0).deriv.abs.mul_left)

/-- The weighted derivative integral is invariant under dilation; in
particular its bound does not involve an inverse power of the radius. -/
theorem scalarScaledBump_derivative_moment (δ : ℝ) (hδ : 0<δ) :
    Integrable (fun z : ℝ => |z| * |deriv (scalarScaledBump δ) z|) ∧
      (∫ z : ℝ, |z| * |deriv (scalarScaledBump δ) z|)=scalarBumpDerivativeMoment := by
  let F := fun z : ℝ => |z| * |deriv (entropyScalarKernel 0) z|
  have he : (fun z : ℝ => |z| * |deriv (scalarScaledBump δ) z|)=
      (fun z => F (δ⁻¹*z)/δ) := by
    funext z
    rw [scalarScaledBump_deriv]
    dsimp [F]
    rw [abs_div,abs_pow,abs_of_pos hδ,abs_mul,abs_of_pos (inv_pos.mpr hδ)]
    rw [show δ⁻¹*z=z/δ by ring]
    field_simp
  rw [he]
  refine ⟨(scalarBumpDerivativeMoment_integrable.comp_mul_left' (inv_ne_zero hδ.ne')).div_const δ,?_⟩
  rw [integral_div,Measure.integral_comp_inv_mul_left,abs_of_pos hδ,smul_eq_mul]
  change δ*scalarBumpDerivativeMoment/δ=scalarBumpDerivativeMoment
  exact mul_div_cancel_left₀ _ hδ.ne'

theorem scalarCompactKernel_derivative_budget (L δ : ℝ) (hL : 0<L) (hδ : 0<δ)
    (hsmall : δ<L/2) :
    (∫ z in Icc (-(L/2)) (L/2), |z| * |(scalarCompactKernel L δ hL hδ).derivative.value z|)≤
      scalarBumpDerivativeMoment := by
  have he : (∫ z in Icc (-(L/2)) (L/2), |z| * |(scalarCompactKernel L δ hL hδ).derivative.value z|)=
      ∫ z in Icc (-(L/2)) (L/2), |z| * |deriv (scalarScaledBump δ) z| := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    dsimp only
    rw [scalarCompactKernel_deriv_centered L δ hL hδ hsmall z (abs_le.mpr hz)]
  rw [he]
  have hb := integral_mono_measure (μ := volume.restrict (Icc (-(L/2)) (L/2))) Measure.restrict_le_self
    (ae_of_all volume (fun z => mul_nonneg (abs_nonneg z) (abs_nonneg _)))
    (scalarScaledBump_derivative_moment δ hδ).1
  exact hb.trans_eq (scalarScaledBump_derivative_moment δ hδ).2

end
end LSV
