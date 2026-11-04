import LSV.ScalarWeakBridge
import LSV.BVThresholdEnergyEntry
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def entropyScalarBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1/(2*((n:ℝ)+1))
  rOut := 1/((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : 0 < (n:ℝ)+1 := by positivity
    apply (div_lt_div_iff₀ (by positivity : 0 < 2*((n:ℝ)+1)) hn).mpr
    nlinarith

def entropyScalarKernel (n : ℕ) : ℝ → ℝ := (entropyScalarBump n).normed volume

def entropyScalarMollify (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  entropyScalarKernel n ⋆[lsmul ℝ ℝ,volume] f

theorem entropyScalarKernel_smooth (n : ℕ) : ContDiff ℝ ∞ (entropyScalarKernel n) :=
  (entropyScalarBump n).contDiff_normed

theorem entropyScalarKernel_compact (n : ℕ) : HasCompactSupport (entropyScalarKernel n) :=
  (entropyScalarBump n).hasCompactSupport_normed

theorem entropyScalarKernel_nonnegative (n : ℕ) (x : ℝ) : 0 ≤ entropyScalarKernel n x :=
  (entropyScalarBump n).nonneg_normed x

def entropyReflectedTest (n : ℕ) (x : ℝ) : scalarCompactTests :=
  ⟨fun t => entropyScalarKernel n (x-t),
    (entropyScalarKernel_smooth n).comp (contDiff_const.sub contDiff_id),by
      let e : ℝ ≃ₜ ℝ :=
        { toFun := fun t => x-t
          invFun := fun t => x-t
          left_inv := fun t => sub_sub_cancel x t
          right_inv := fun t => sub_sub_cancel x t
          continuous_toFun := continuous_const.sub continuous_id
          continuous_invFun := continuous_const.sub continuous_id }
      exact (entropyScalarKernel_compact n).comp_homeomorph e⟩

theorem entropyReflectedTest_derivative (n : ℕ) (x t : ℝ) :
    deriv (entropyReflectedTest n x : ℝ → ℝ) t = -deriv (entropyScalarKernel n) (x-t) := by
  have hd := ((entropyScalarKernel_smooth n).differentiable (by simp) (x-t)).hasDerivAt.comp t
    ((hasDerivAt_const t x).sub (hasDerivAt_id t))
  simpa only [entropyReflectedTest,Function.comp_def,mul_neg,mul_one,sub_zero,zero_sub] using hd.deriv

theorem entropyReflectedTest_support (n : ℕ) (x : ℝ) :
    tsupport (entropyReflectedTest n x : ℝ → ℝ) ⊆ Metric.closedBall x (1/((n:ℝ)+1)) := by
  apply closure_minimal ?_ Metric.isClosed_closedBall
  intro t ht
  have hk : x-t ∈ Function.support (entropyScalarKernel n) := ht
  rw [entropyScalarKernel,(entropyScalarBump n).support_normed_eq] at hk
  have hh : ‖x-t‖ < 1/((n:ℝ)+1) := by
    simpa only [Metric.mem_ball,dist_zero_right,entropyScalarBump] using hk
  simpa only [Metric.mem_closedBall,Real.norm_eq_abs,Real.dist_eq,abs_sub_comm] using hh.le

theorem entropyScalarMollify_derivative (n : ℕ) (f : ℝ → ℝ)
    (hf : Integrable f volume) (x : ℝ) :
    deriv (entropyScalarMollify n f) x = ∫ t, f t*deriv (entropyScalarKernel n) (x-t) := by
  have hd := (entropyScalarKernel_compact n).hasDerivAt_convolution_right (lsmul ℝ ℝ)
    hf.locallyIntegrable ((entropyScalarKernel_smooth n).of_le (by simp : (1:ℕ∞) ≤ ∞)) x
  have he : entropyScalarMollify n f=f ⋆[lsmul ℝ ℝ,volume] entropyScalarKernel n := by
    funext y
    rw [entropyScalarMollify,convolution_lsmul_swap,convolution_def]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => mul_comm _ _)
  rw [he,hd.deriv,convolution_def]
  rfl

/-- The positive distribution test implies the derivative sign of each
localized mollification. Only local L1 on J is used; no global time bound. -/
theorem local_distribution_mollify_deriv_nonpos
    (f : ℝ → ℝ) (l r u v : ℝ) (hf : IntegrableOn f (Icc u v) volume)
    (hJ : Icc u v ⊆ Ioo l r)
    (hweak : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
      (∀ t, 0 ≤ φ t) → 0 ≤ ∫ t, f t*deriv (φ : ℝ → ℝ) t)
    (n : ℕ) (x : ℝ)
    (hs : tsupport (entropyReflectedTest n x : ℝ → ℝ) ⊆ Icc u v) :
    deriv (entropyScalarMollify n ((Icc u v).indicator f)) x ≤ 0 := by
  have hi : Integrable ((Icc u v).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf
  have hw := hweak (entropyReflectedTest n x) (hs.trans hJ)
    (fun t => entropyScalarKernel_nonnegative n (x-t))
  have he : (∫ t, f t*deriv (entropyReflectedTest n x : ℝ → ℝ) t)=
      ∫ t, (Icc u v).indicator f t*deriv (entropyReflectedTest n x : ℝ → ℝ) t := by
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by
      by_cases ht : t ∈ Icc u v
      · simp [ht]
      · have hn : t ∉ tsupport (entropyReflectedTest n x : ℝ → ℝ) := fun h => ht (hs h)
        change f t*deriv (entropyReflectedTest n x : ℝ → ℝ) t =
          (Icc u v).indicator f t*deriv (entropyReflectedTest n x : ℝ → ℝ) t
        rw [deriv_of_notMem_tsupport hn]
        simp)
  rw [he] at hw
  simp only [entropyReflectedTest_derivative,mul_neg,integral_neg] at hw
  rw [entropyScalarMollify_derivative n _ hi]
  linarith
end
end LSV
