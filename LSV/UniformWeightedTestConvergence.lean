import LSV.ActualWeakScalarLimit

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Uniform approximation of TESTS, against an arbitrary integrable signed
field. Neither a bounded density nor pointwise control of the field is needed. -/
theorem uniform_weighted_tests_L1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u F : Ω → ℝ) (Fn : ℕ → Ω → ℝ) (hu : Integrable u μ)
    (hF : AEStronglyMeasurable F μ) (hFn : ∀ n, AEStronglyMeasurable (Fn n) μ)
    (C : ℝ) (hbound : ∀ᵐ x ∂μ, |F x| ≤ C)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (herror : ∀ n, ∀ᵐ x ∂μ, |Fn n x-F x| ≤ ε n)
    (hzero : Tendsto ε atTop (𝓝 0)) :
    Integrable (fun x => F x*u x) μ ∧
    (∀ n, Integrable (fun x => Fn n x*u x) μ) ∧
    Tendsto (fun n => ∫ x, |Fn n x*u x-F x*u x| ∂μ) atTop (𝓝 0) := by
  have hi : Integrable (fun x => F x*u x) μ := hu.bdd_mul hF
    (by simpa only [Real.norm_eq_abs] using hbound)
  have hin n : Integrable (fun x => Fn n x*u x) μ := by
    apply hu.bdd_mul (hFn n) (c := C+ε n)
    filter_upwards [hbound,herror n] with x hx he
    have hh := abs_add_le (Fn n x-F x) (F x)
    rw [sub_add_cancel] at hh
    simpa only [Real.norm_eq_abs] using (hh.trans (by linarith))
  refine ⟨hi,hin,?_⟩
  have hb n : (∫ x, |Fn n x*u x-F x*u x| ∂μ) ≤ ε n*(∫ x, |u x| ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((hin n).sub hi).abs (hu.abs.const_mul (ε n))
    filter_upwards [herror n] with x hx
    change |Fn n x*u x-F x*u x| ≤ ε n*|u x|
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) hb
  simpa only [zero_mul] using hzero.mul_const (∫ x, |u x| ∂μ)

/-- The corresponding genuine integral convergence, retaining all
integrability conclusions for later finite sums and weak equations. -/
theorem uniform_weighted_tests_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u F : Ω → ℝ) (Fn : ℕ → Ω → ℝ) (hu : Integrable u μ)
    (hF : AEStronglyMeasurable F μ) (hFn : ∀ n, AEStronglyMeasurable (Fn n) μ)
    (C : ℝ) (hbound : ∀ᵐ x ∂μ, |F x| ≤ C)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (herror : ∀ n, ∀ᵐ x ∂μ, |Fn n x-F x| ≤ ε n)
    (hzero : Tendsto ε atTop (𝓝 0)) :
    Integrable (fun x => F x*u x) μ ∧
    (∀ n, Integrable (fun x => Fn n x*u x) μ) ∧
    Tendsto (fun n => ∫ x, Fn n x*u x ∂μ) atTop (𝓝 (∫ x, F x*u x ∂μ)) := by
  obtain ⟨hi,hin,hl⟩ := uniform_weighted_tests_L1 μ u F Fn hu hF hFn C hbound ε hε herror hzero
  refine ⟨hi,hin,?_⟩
  have ht := l1_test_integral_tendsto (μ := μ) (fun n x => Fn n x*u x) (fun x => F x*u x)
    (fun _ => 1) 1 hin hi aestronglyMeasurable_const zero_le_one
    (ae_of_all _ (fun _ => by simp)) hl
  simpa only [mul_one] using ht
end
end LSV
