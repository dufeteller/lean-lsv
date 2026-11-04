import LSV.ScalarBoundedTestApproximation
import LSV.ScalarWholeLineIntegratedEquation

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Dominated convergence for bounded tests against an arbitrary probability.
In particular the initial law need not have a density or any moment. -/
theorem scalar_probability_bounded_integral_tendsto
    (μ : ProbabilityMeasure ℝ) (fn : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (fn n) (μ : Measure ℝ))
    (C : ℝ) (hb : ∀ n x, ‖fn n x‖ ≤ C)
    (hl : ∀ x, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, fn n x ∂(μ : Measure ℝ)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) := by
  exact tendsto_integral_of_dominated_convergence (fun _ => C) hm
    (integrable_const C) (fun n => ae_of_all _ (hb n)) (ae_of_all _ hl)

theorem scalarCutoffTest_integral_tendsto
    (μ : ProbabilityMeasure ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (C : ℝ) (hb : ∀ x, |f x|+|deriv f x|+|deriv (deriv f) x| ≤ C) :
    Tendsto (fun n => ∫ x, scalarCutoffTest n f x ∂(μ : Measure ℝ)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) := by
  obtain ⟨B, hB, hjet⟩ := scalarCutoffTest_uniform_jets f hf C hb
  apply scalar_probability_bounded_integral_tendsto μ _ f
    (fun n => (scalarCutoffTest_smooth_compact n f hf).1.continuous.aestronglyMeasurable) B
  · intro n x
    rw [Real.norm_eq_abs]
    linarith [hjet n x, abs_nonneg (deriv (scalarCutoffTest n f) x),
      abs_nonneg (deriv (deriv (scalarCutoffTest n f)) x)]
  · intro x
    exact (scalarCutoffTest_jet_tendsto f x).1

/-- A common bound for the generator integrands of the compact approximants.
No spatial derivative of the coefficient is used. -/
theorem scalarCutoffTest_generator_pointwise_bound
    (a : ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |a x| ≤ A)
    (f : ℝ → ℝ) (B : ℝ)
    (hb : ∀ n x, |scalarCutoffTest n f x|+|deriv (scalarCutoffTest n f) x|+
      |deriv (deriv (scalarCutoffTest n f)) x| ≤ B) (n : ℕ) (x : ℝ) :
    ‖a x/2 * (deriv (deriv (scalarCutoffTest n f)) x -
      deriv (scalarCutoffTest n f) x)‖ ≤ A/2*B := by
  rw [norm_mul, norm_div, Real.norm_eq_abs, show ‖(2:ℝ)‖ = 2 by norm_num,
    Real.norm_eq_abs]
  apply mul_le_mul (div_le_div_of_nonneg_right (ha x) (by norm_num)) _
    (abs_nonneg _) (div_nonneg hA (by norm_num))
  have hh := norm_sub_le (deriv (deriv (scalarCutoffTest n f)) x)
    (deriv (scalarCutoffTest n f) x)
  simp only [Real.norm_eq_abs] at hh
  linarith [hb n x, abs_nonneg (scalarCutoffTest n f x)]

theorem scalarCutoffTest_generator_integral_tendsto
    (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ) (ha : Measurable a)
    (A : ℝ) (hA : 0 ≤ A) (hab : ∀ x, |a x| ≤ A)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (C : ℝ) (hb : ∀ x, |f x|+|deriv f x|+|deriv (deriv f) x| ≤ C) :
    Tendsto (fun n => ∫ x, a x/2 * (deriv (deriv (scalarCutoffTest n f)) x -
      deriv (scalarCutoffTest n f) x) ∂(μ : Measure ℝ)) atTop
      (𝓝 (∫ x, a x/2 * (deriv (deriv f) x - deriv f x) ∂(μ : Measure ℝ))) := by
  obtain ⟨B, hB, hjet⟩ := scalarCutoffTest_uniform_jets f hf C hb
  refine scalar_probability_bounded_integral_tendsto μ _ _ ?_ (A/2*B)
    (scalarCutoffTest_generator_pointwise_bound a A hA hab f B hjet) ?_
  · intro n
    have hf₁ : ContDiff ℝ ∞ (deriv (scalarCutoffTest n f)) :=
      (scalarCutoffTest_smooth_compact n f hf).1.deriv'
    have hf₂ : ContDiff ℝ ∞ (deriv (deriv (scalarCutoffTest n f))) := hf₁.deriv'
    exact ((ha.div_const 2).mul
      (hf₂.continuous.measurable.sub hf₁.continuous.measurable)).aestronglyMeasurable
  · intro x
    exact ((scalarCutoffTest_jet_tendsto f x).2.2.sub
      (scalarCutoffTest_jet_tendsto f x).2.1).const_mul (a x/2)

/-- The integrated weak equation extends from compact tests to smooth
bounded tests with bounded first two derivatives. The coefficient remains
merely Borel in time and the initial law is an arbitrary probability. -/
theorem scalar_continuous_equation_bounded_test
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (T A : ℝ) (hA : 0 ≤ A)
    (hab : ∀ t ∈ Icc 0 T, ∀ x, |a (t,x)| ≤ A)
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t ∈ Icc 0 T, (∫ x, f x ∂(q t : Measure ℝ)) =
        (∫ x, f x ∂(q 0 : Measure ℝ)) +
          ∫ s in 0..t, (∫ x, a (s,x)/2 * (deriv (deriv f) x - deriv f x)
            ∂(q s : Measure ℝ)))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (C : ℝ)
    (hb : ∀ x, |f x|+|deriv f x|+|deriv (deriv f) x| ≤ C) :
    ∀ t ∈ Icc 0 T, (∫ x, f x ∂(q t : Measure ℝ)) =
      (∫ x, f x ∂(q 0 : Measure ℝ)) +
        ∫ s in 0..t, (∫ x, a (s,x)/2 * (deriv (deriv f) x - deriv f x)
          ∂(q s : Measure ℝ)) := by
  intro t ht
  obtain ⟨B, hB, hjet⟩ := scalarCutoffTest_uniform_jets f hf C hb
  have htime : Tendsto
      (fun n => ∫ s in 0..t, (∫ x, a (s,x)/2 *
        (deriv (deriv (scalarCutoffTest n f)) x - deriv (scalarCutoffTest n f) x)
          ∂(q s : Measure ℝ))) atTop
      (𝓝 (∫ s in 0..t, (∫ x, a (s,x)/2 *
        (deriv (deriv f) x - deriv f x) ∂(q s : Measure ℝ)))) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    apply tendsto_integral_of_dominated_convergence (fun _ => A/2*B)
    · intro n
      have hf₁ : ContDiff ℝ ∞ (deriv (scalarCutoffTest n f)) :=
        (scalarCutoffTest_smooth_compact n f hf).1.deriv'
      have hf₂ : ContDiff ℝ ∞ (deriv (deriv (scalarCutoffTest n f))) := hf₁.deriv'
      exact (scalar_narrow_pairing_measurable q hq _
        ((ha.div_const 2).mul ((hf₂.continuous.measurable.sub
          hf₁.continuous.measurable).comp measurable_snd))).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      simpa using norm_integral_le_of_norm_le_const (μ := (q s : Measure ℝ))
        (ae_of_all _ (scalarCutoffTest_generator_pointwise_bound
          (fun x => a (s,x)) A hA (hab s hsT) f B hjet n))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact scalarCutoffTest_generator_integral_tendsto (q s) (fun x => a (s,x))
        (ha.comp (measurable_const.prodMk measurable_id)) A hA
        (hab s ⟨hs.1.le, hs.2.trans ht.2⟩) f hf C hb
  have hleft := scalarCutoffTest_integral_tendsto (q t) f hf C hb
  have hright := (scalarCutoffTest_integral_tendsto (q 0) f hf C hb).add htime
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Filter.Eventually.of_forall (fun n => (heq (scalarCutoffTest n f)
    (scalarCutoffTest_smooth_compact n f hf).1
    (scalarCutoffTest_smooth_compact n f hf).2 t ht).symm)

end
end LSV
