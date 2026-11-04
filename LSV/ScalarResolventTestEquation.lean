import LSV.ScalarResolventTests
import LSV.ScalarIntegralProductRule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fubini identifies the resolvent test against a law with the original
test against its actual potential. Singular laws, including the initial
law, are allowed. -/
theorem scalarResolventTest_duality (μ : ProbabilityMeasure ℝ)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (hi : Integrable φ) :
    (∫ x, scalarResolventTest φ x ∂(μ : Measure ℝ)) =
      ∫ y, scalarResolventPotential μ y * φ y := by
  let F := fun z : ℝ × ℝ => scalarResolventKernel (z.1-z.2)*φ z.1
  have hm : Continuous F :=
    (scalarResolventKernel_continuous.comp (continuous_fst.sub continuous_snd)).mul
      (hφ.comp continuous_fst)
  have hF : Integrable F (volume.prod (μ : Measure ℝ)) := by
    apply ((hi.norm.const_mul (1/2)).comp_fst (μ : Measure ℝ)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun z => by
      change ‖scalarResolventKernel (z.1-z.2)*φ z.1‖ ≤ (1/2)*‖φ z.1‖
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (scalarResolventKernel_bounds _).1]
      exact mul_le_mul_of_nonneg_right (scalarResolventKernel_bounds _).2 (norm_nonneg _))
  calc
    _ = ∫ x, (∫ y, scalarResolventKernel (y-x)*φ y) ∂(μ : Measure ℝ) :=
      integral_congr_ae (ae_of_all _ (scalarResolventTest_reflected φ))
    _ = ∫ y, ∫ x, scalarResolventKernel (y-x)*φ y ∂(μ : Measure ℝ) :=
      (integral_integral_swap hF).symm
    _ = _ := integral_congr_ae (ae_of_all _ (fun y => integral_mul_const (φ y) _))

def scalarResolventTestSource (q : ℝ → ProbabilityMeasure ℝ)
    (a : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, a (t,x)/2 * (scalarResolventTest φ x - φ x - scalarResolventTest (deriv φ) x)
    ∂(q t : Measure ℝ)

/-- Uniform boundedness and measurability of this time source follow from
bounded a and mass one. No derivative in time is required. -/
theorem scalarResolventTestSource_integrable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (T A : ℝ) (hA : 0 ≤ A)
    (hab : ∀ t ∈ Icc 0 T, ∀ x, |a (t,x)| ≤ A)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    IntegrableOn (scalarResolventTestSource q a φ) (Icc 0 T) := by
  have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  let G := fun x => scalarResolventTest φ x-φ x-scalarResolventTest (deriv φ) x
  have hG : Continuous G := ((scalarResolventTest_smooth φ hφ hk).continuous.sub
    hφ.continuous).sub (scalarResolventTest_smooth (deriv φ) hd hk.deriv).continuous
  obtain ⟨C₀,h₀⟩ := hφ.continuous.bounded_above_of_compact_support hk
  obtain ⟨C₁,h₁⟩ := hd.continuous.bounded_above_of_compact_support hk.deriv
  have hbG (x : ℝ) : ‖G x‖ ≤ 2*C₀+C₁ := by
    have hh₀ := scalarResolventTest_bound φ C₀ (by simpa only [Real.norm_eq_abs] using h₀) x
    have hh₁ := scalarResolventTest_bound (deriv φ) C₁
      (by simpa only [Real.norm_eq_abs] using h₁) x
    have hsum := (norm_sub_le (scalarResolventTest φ x-φ x)
      (scalarResolventTest (deriv φ) x)).trans (add_le_add
        (norm_sub_le (scalarResolventTest φ x) (φ x)) le_rfl)
    simp only [Real.norm_eq_abs] at hsum
    have hx := h₀ x
    rw [Real.norm_eq_abs] at hx
    change |scalarResolventTest φ x-φ x-scalarResolventTest (deriv φ) x| ≤ _
    linarith
  have hm := scalar_narrow_pairing_measurable q hq (fun z => a z/2*G z.2)
    ((ha.div_const 2).mul (hG.measurable.comp measurable_snd))
  apply (integrable_const (A/2*(2*C₀+C₁))).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa [scalarResolventTestSource, G] using
    norm_integral_le_of_norm_le_const (μ := (q t : Measure ℝ))
      (f := fun x => a (t,x)/2*G x) (ae_of_all _ (fun x => by
        rw [norm_mul, norm_div, Real.norm_eq_abs, show ‖(2:ℝ)‖ = 2 by norm_num]
        exact mul_le_mul (div_le_div_of_nonneg_right (hab t ht x) (by norm_num))
          (hbG x) (norm_nonneg _) (div_nonneg hA (by norm_num))))

/-- The scalar weak equation tested with the actual resolvent convolution.
Its differentiated form and all bounded-test premises have been proved. -/
theorem scalar_resolvent_test_equation
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (T A : ℝ) (hA : 0 ≤ A)
    (hab : ∀ t ∈ Icc 0 T, ∀ x, |a (t,x)| ≤ A)
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t ∈ Icc 0 T, (∫ x, f x ∂(q t : Measure ℝ)) =
        (∫ x, f x ∂(q 0 : Measure ℝ)) +
          ∫ s in 0..t, (∫ x, a (s,x)/2 * (deriv (deriv f) x - deriv f x)
            ∂(q s : Measure ℝ)))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∀ t ∈ Icc 0 T,
      (∫ x, scalarResolventPotential (q t) x*φ x) =
        (∫ x, scalarResolventPotential (q 0) x*φ x) +
          ∫ s in 0..t, scalarResolventTestSource q a φ s := by
  obtain ⟨C,hC⟩ := scalarResolventTest_bounded_jets φ hφ hk
  have hh := scalar_continuous_equation_bounded_test q hq a ha T A hA hab heq
    (scalarResolventTest φ) (scalarResolventTest_smooth φ hφ hk) C hC
  intro t ht
  have h := hh t ht
  rw [scalarResolventTest_duality (q t) φ hφ.continuous
    (hφ.continuous.integrable_of_hasCompactSupport hk),
    scalarResolventTest_duality (q 0) φ hφ.continuous
    (hφ.continuous.integrable_of_hasCompactSupport hk)] at h
  simp_rw [scalarResolventTest_green φ hφ hk, scalarResolventTest_deriv φ hφ hk] at h
  exact h

def scalarResolventMoment (q : ℝ → ProbabilityMeasure ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, scalarResolventPotential (q t) x*φ x

/-- Temporal facts for each fixed spatial resolvent test. The square in this
predicate is the square of a scalar tested moment, NOT the full spatial
resolvent energy. Identifying that energy remains a separate obligation. -/
def HasScalarResolventTemporalTests (q : ℝ → ProbabilityMeasure ℝ)
    (a : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    IntervalIntegrable (scalarResolventTestSource q a φ) volume 0 T ∧
    (∀ t ∈ Icc 0 T, scalarResolventMoment q φ t = scalarResolventMoment q φ 0 +
      ∫ s in 0..t, scalarResolventTestSource q a φ s) ∧
    AbsolutelyContinuousOnInterval (scalarResolventMoment q φ) 0 T ∧
    (∀ t ∈ Icc 0 T, (scalarResolventMoment q φ t)^2-(scalarResolventMoment q φ 0)^2 =
      ∫ s in 0..t, 2*scalarResolventMoment q φ s*scalarResolventTestSource q a φ s)

theorem scalar_resolvent_temporal_tests
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (T A : ℝ) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hab : ∀ t ∈ Icc 0 T, ∀ x, |a (t,x)| ≤ A)
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t ∈ Icc 0 T, (∫ x, f x ∂(q t : Measure ℝ)) =
        (∫ x, f x ∂(q 0 : Measure ℝ)) +
          ∫ s in 0..t, (∫ x, a (s,x)/2 * (deriv (deriv f) x - deriv f x)
            ∂(q s : Measure ℝ))) : HasScalarResolventTemporalTests q a T := by
  intro φ hφ hk
  have hi := scalarResolventTestSource_integrable q hq a ha T A hA hab φ hφ hk
  have hiT : IntervalIntegrable (scalarResolventTestSource q a φ) volume 0 T := by
    apply IntegrableOn.intervalIntegrable
    simpa only [uIcc_of_le hT] using hi
  have he : ∀ t ∈ Icc 0 T, scalarResolventMoment q φ t = scalarResolventMoment q φ 0 +
      ∫ s in 0..t, scalarResolventTestSource q a φ s :=
    scalar_resolvent_test_equation q hq a ha T A hA hab heq φ hφ hk
  refine ⟨hiT, he, scalar_integrated_equation_absolutelyContinuous _ _ T hT hiT he, ?_⟩
  intro t ht
  have hit : IntervalIntegrable (scalarResolventTestSource q a φ) volume 0 t := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hi.mono_set (Icc_subset_Icc_right ht.2)
  exact scalar_integrated_square_identity _ _ t ht.1 hit
    (fun s hs => he s ⟨hs.1,hs.2.trans ht.2⟩)

/-- The temporal square identity also applies to the difference of two
laws, for any fixed spatial test. Both sources are those derived from their
weak equations; no time derivative of either law is assumed. -/
theorem scalar_resolvent_difference_moment_square
    (μ ν : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ) (T : ℝ)
    (hμ : HasScalarResolventTemporalTests μ a T)
    (hν : HasScalarResolventTemporalTests ν a T)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (scalarResolventMoment μ φ t-scalarResolventMoment ν φ t)^2-
      (scalarResolventMoment μ φ 0-scalarResolventMoment ν φ 0)^2 =
        ∫ s in 0..t, 2*(scalarResolventMoment μ φ s-scalarResolventMoment ν φ s)*
          (scalarResolventTestSource μ a φ s-scalarResolventTestSource ν a φ s) := by
  obtain ⟨hiμ, heμ, _, _⟩ := hμ φ hφ hk
  obtain ⟨hiν, heν, _, _⟩ := hν φ hφ hk
  have hsub (s : ℝ) (hs : s ∈ Icc 0 T) :
      uIcc 0 s ⊆ uIcc 0 T := by
    rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc_right hs.2
  have hiμt := hiμ.mono_set (hsub t ht)
  have hiνt := hiν.mono_set (hsub t ht)
  apply scalar_integrated_square_identity _ _ t ht.1 (hiμt.sub hiνt)
  intro s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
  rw [heμ s hsT, heν s hsT,
    intervalIntegral.integral_sub (hiμ.mono_set (hsub s hsT)) (hiν.mono_set (hsub s hsT))]
  ring

end
end LSV
