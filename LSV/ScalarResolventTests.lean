import LSV.ScalarResolventIntegrable
import LSV.ScalarBoundedTestEquation
import Mathlib.Analysis.Calculus.ContDiff.Convolution

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The resolvent of a spatial test, constructed with the same Green kernel
as the potential of the scalar law. -/
def scalarResolventTest (φ : ℝ → ℝ) : ℝ → ℝ :=
  scalarResolventKernel ⋆[lsmul ℝ ℝ, volume] φ

theorem scalarResolventTest_smooth (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ContDiff ℝ ∞ (scalarResolventTest φ) :=
  hk.contDiff_convolution_right (lsmul ℝ ℝ)
    scalarResolventKernel_integrable.locallyIntegrable hφ

theorem scalarResolventTest_deriv (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    deriv (scalarResolventTest φ) = scalarResolventTest (deriv φ) := by
  funext x
  exact (hk.hasDerivAt_convolution_right (lsmul ℝ ℝ)
    scalarResolventKernel_integrable.locallyIntegrable (hφ.of_le (by simp)) x).deriv

theorem scalarResolventTest_second_deriv (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    deriv (deriv (scalarResolventTest φ)) = scalarResolventTest (deriv (deriv φ)) := by
  rw [scalarResolventTest_deriv φ hφ hk]
  have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  exact scalarResolventTest_deriv (deriv φ) hd hk.deriv

theorem scalarResolventTest_integrand_integrable
    (φ : ℝ → ℝ) (hφ : Continuous φ) (C : ℝ) (hb : ∀ x, |φ x| ≤ C) (x : ℝ) :
    Integrable (fun y => scalarResolventKernel y * φ (x-y)) := by
  apply (scalarResolventKernel_integrable.mul_const C).mono'
    (scalarResolventKernel_continuous.mul
      (hφ.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  exact ae_of_all _ (fun y => by
    change ‖scalarResolventKernel y * φ (x-y)‖ ≤ scalarResolventKernel y*C
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (scalarResolventKernel_bounds y).1,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb (x-y)) (scalarResolventKernel_bounds y).1)

theorem scalarResolventTest_bound (φ : ℝ → ℝ) (C : ℝ)
    (hb : ∀ x, |φ x| ≤ C) (x : ℝ) : |scalarResolventTest φ x| ≤ C := by
  change |∫ y, scalarResolventKernel y * φ (x-y)| ≤ C
  have hh := norm_integral_le_of_norm_le
    (scalarResolventKernel_integrable.mul_const C) (ae_of_all _ (fun y => show
      ‖scalarResolventKernel y * φ (x-y)‖ ≤ scalarResolventKernel y*C from by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (scalarResolventKernel_bounds y).1,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb (x-y)) (scalarResolventKernel_bounds y).1))
  simpa only [Real.norm_eq_abs, integral_mul_const, scalarResolventKernel_mass, one_mul] using hh

/-- All three bounded-test requirements are consequences of a compact smooth
test. They are not assumptions on the scalar solution. -/
theorem scalarResolventTest_bounded_jets (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ x, |scalarResolventTest φ x| +
      |deriv (scalarResolventTest φ) x|+|deriv (deriv (scalarResolventTest φ)) x| ≤ C := by
  have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv φ)) := hd.deriv'
  obtain ⟨C₀, h₀⟩ := hφ.continuous.bounded_above_of_compact_support hk
  obtain ⟨C₁, h₁⟩ := hd.continuous.bounded_above_of_compact_support hk.deriv
  obtain ⟨C₂, h₂⟩ := hdd.continuous.bounded_above_of_compact_support hk.deriv.deriv
  refine ⟨C₀+C₁+C₂, ?_⟩
  intro x
  rw [scalarResolventTest_second_deriv φ hφ hk, scalarResolventTest_deriv φ hφ hk]
  exact add_le_add (add_le_add
    (scalarResolventTest_bound φ C₀ (by simpa only [Real.norm_eq_abs] using h₀) x)
    (scalarResolventTest_bound (deriv φ) C₁ (by simpa only [Real.norm_eq_abs] using h₁) x))
    (scalarResolventTest_bound (deriv (deriv φ)) C₂
      (by simpa only [Real.norm_eq_abs] using h₂) x)

/-- Alternative convolution expression suited to the already verified Green
identity. The reflection does not differentiate the corner of the kernel. -/
theorem scalarResolventTest_reflected (φ : ℝ → ℝ) (x : ℝ) :
    scalarResolventTest φ x = ∫ y, scalarResolventKernel (y-x)*φ y := by
  change (∫ y, scalarResolventKernel y*φ (x-y)) = _
  rw [← integral_sub_left_eq_self (fun y => scalarResolventKernel y*φ (x-y)) volume x]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    simp only [sub_sub_cancel, scalarResolventKernel, abs_sub_comm])

/-- The actual test solves ψ'' = ψ - φ. This is derived from the Green
identity and differentiation under convolution, including the kernel corner. -/
theorem scalarResolventTest_green (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (x : ℝ) :
    deriv (deriv (scalarResolventTest φ)) x = scalarResolventTest φ x - φ x := by
  have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv φ)) := hd.deriv'
  have hi (g : ℝ → ℝ) (hg : Continuous g) (hgk : HasCompactSupport g) :
      Integrable (fun y => scalarResolventKernel (y-x)*g y) := by
    obtain ⟨C,hC⟩ := hg.bounded_above_of_compact_support hgk
    exact (scalarResolventKernel_integrable.comp_sub_right x).mul_bdd hg.aestronglyMeasurable
      (ae_of_all _ hC)
  have he := scalarResolventKernel_green φ hφ hk x
  simp only [mul_sub] at he
  rw [integral_sub (hi φ hφ.continuous hk)
    (hi (deriv (deriv φ)) hdd.continuous hk.deriv.deriv)] at he
  rw [scalarResolventTest_second_deriv φ hφ hk, scalarResolventTest_reflected,
    scalarResolventTest_reflected]
  linarith

end
end LSV
