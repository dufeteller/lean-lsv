import LSV.ScalarSmoothTestSeparation
import LSV.NarrowContinuousKernel
import Mathlib.Probability.Kernel.MeasurableIntegral

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Weak convergence of probabilities and local uniform convergence of a
bounded multiplier identify a compactly supported weighted moment. -/
theorem scalar_weighted_narrow_integral_tendsto
    (μn : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hμ : Tendsto μn atTop (𝓝 μ))
    (cn : ℕ → ℝ → ℝ) (c : ℝ → ℝ)
    (hcn : ∀ n,Continuous (cn n)) (hc : Continuous c)
    (B : ℝ) (hB : 0≤B) (hbn : ∀ n x,|cn n x|≤B) (hb : ∀ x,|c x|≤B)
    (g : ℝ →ᵇ ℝ) (R : ℝ) (hg : ∀ x,R≤|x|→g x=0)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (her : ∀ n x,|x|≤R→|cn n x-c x|≤e n) :
    Tendsto (fun n => ∫ x,cn n x*g x ∂(μn n : Measure ℝ)) atTop
      (𝓝 (∫ x,c x*g x ∂(μ : Measure ℝ))) := by
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => c x*g x) (hc.mul g.continuous) (B*‖g‖) (fun x => by
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul (hb x) (g.norm_coe_le_norm x) (norm_nonneg _) hB)
  let Fn : ℕ → ℝ →ᵇ ℝ := fun n => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => cn n x*g x) ((hcn n).mul g.continuous) (B*‖g‖) (fun x => by
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul (hbn n x) (g.norm_coe_le_norm x) (norm_nonneg _) hB)
  have hd (n : ℕ) :
      |(∫ x,Fn n x ∂(μn n : Measure ℝ))-(∫ x,F x ∂(μn n : Measure ℝ))|≤|e n| * ‖g‖ := by
    apply scalar_probability_integral_distance_bound
    intro x
    change |cn n x*g x-c x*g x|≤_
    by_cases hx : |x|≤R
    · rw [← sub_mul,abs_mul]
      exact mul_le_mul ((her n x hx).trans (le_abs_self _))
        (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x)
        (abs_nonneg _) (abs_nonneg _)
    · rw [hg x (le_of_lt (lt_of_not_ge hx)),mul_zero,mul_zero,sub_self,abs_zero]
      positivity
  have hzero : Tendsto
      (fun n => (∫ x,Fn n x ∂(μn n : Measure ℝ))-(∫ x,F x ∂(μn n : Measure ℝ)))
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using hd n)
      (by simpa using he.abs.mul_const ‖g‖)
  have hfixed := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) F
  change Tendsto (fun n => ∫ x,Fn n x ∂(μn n : Measure ℝ)) atTop (𝓝 (∫ x,F x ∂(μ : Measure ℝ)))
  simpa only [sub_add_cancel,zero_add] using hzero.add hfixed

/-- A bounded Borel multiplier is integrated against a continuous curve of
probabilities using its measurable Markov kernel. No density is required. -/
theorem scalar_narrow_pairing_measurable (μ : ℝ → ProbabilityMeasure ℝ) (hμ : Continuous μ)
    (A : ℝ × ℝ → ℝ) (hA : Measurable A) :
    StronglyMeasurable (fun t => ∫ x,A (t,x) ∂(μ t : Measure ℝ)) := by
  exact hA.stronglyMeasurable.integral_kernel_prod_right'
    (κ := narrowContinuousKernel μ hμ)

/-- Dominated convergence in time for the weighted moments used by the
scalar equation. Spatial continuity of the limiting coefficient is needed
only at almost every time. The coefficient may be Borel in time. -/
theorem scalar_weighted_time_integral_tendsto
    (T : ℝ) (μn : ℕ → ℝ → ProbabilityMeasure ℝ) (μ : ℝ → ProbabilityMeasure ℝ)
    (hμn : ∀ n,Continuous (μn n)) (hμ : Continuous μ)
    (hlim : ∀ᵐ t ∂volume.restrict (Icc 0 T),Tendsto (fun n => μn n t) atTop (𝓝 (μ t)))
    (An : ℕ → ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (hmn : ∀ n,Measurable (An n)) (hm : Measurable A)
    (hcn : ∀ n t,Continuous (fun x => An n (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 T),Continuous (fun x => A (t,x)))
    (B : ℝ) (hB : 0≤B)
    (hbn : ∀ n,∀ t∈Icc 0 T,∀ x,|An n (t,x)|≤B)
    (hb : ∀ t∈Icc 0 T,∀ x,|A (t,x)|≤B)
    (g : ℝ →ᵇ ℝ) (R : ℝ) (hg : ∀ x,R≤|x|→g x=0)
    (e : ℕ → ℝ → ℝ)
    (he : ∀ᵐ t ∂volume.restrict (Icc 0 T),Tendsto (fun n => e n t) atTop (𝓝 0))
    (her : ∀ᵐ t ∂volume.restrict (Icc 0 T),∀ n x,|x|≤R→|An n (t,x)-A (t,x)|≤e n t)
    (β : ℝ → ℝ) (hβ : Continuous β) :
    Tendsto (fun n => ∫ t in Icc 0 T,β t*(∫ x,An n (t,x)*g x ∂(μn n t : Measure ℝ)))
      atTop (𝓝 (∫ t in Icc 0 T,β t*(∫ x,A (t,x)*g x ∂(μ t : Measure ℝ)))) := by
  apply tendsto_integral_of_dominated_convergence (fun t => |β t| * (B*‖g‖))
  · intro n
    exact (hβ.stronglyMeasurable.mul (scalar_narrow_pairing_measurable (μn n) (hμn n)
      (fun z => An n z*g z.2) ((hmn n).mul (g.continuous.measurable.comp measurable_snd)))).aestronglyMeasurable
  · exact ((hβ.abs.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa using norm_integral_le_of_norm_le_const (μ := (μn n t : Measure ℝ))
      (f := fun x => An n (t,x)*g x) (C := B*‖g‖) (ae_of_all _ (fun x => by
        rw [norm_mul,Real.norm_eq_abs]
        exact mul_le_mul (hbn n t ht x) (g.norm_coe_le_norm x) (norm_nonneg _) hB))
  · filter_upwards [hlim,hc,he,her,ae_restrict_mem measurableSet_Icc] with t ht hct het hert htt
    exact (scalar_weighted_narrow_integral_tendsto (fun n => μn n t) (μ t) ht
      (fun n x => An n (t,x)) (fun x => A (t,x)) (fun n => hcn n t) hct
      B hB (fun n => hbn n t htt) (hb t htt) g R hg (fun n => e n t) het hert).const_mul (β t)

/-- Fixed bounded continuous moments pass through time integration without
requiring a density or any initial moment. -/
theorem scalar_narrow_moment_time_integral_tendsto
    (T : ℝ) (μn : ℕ → ℝ → ProbabilityMeasure ℝ) (μ : ℝ → ProbabilityMeasure ℝ)
    (hμn : ∀ n,Continuous (μn n))
    (hlim : ∀ᵐ t ∂volume.restrict (Icc 0 T),Tendsto (fun n => μn n t) atTop (𝓝 (μ t)))
    (f : ℝ →ᵇ ℝ) (β : ℝ → ℝ) (hβ : Continuous β) :
    Tendsto (fun n => ∫ t in Icc 0 T,β t*(∫ x,f x ∂(μn n t : Measure ℝ))) atTop
      (𝓝 (∫ t in Icc 0 T,β t*(∫ x,f x ∂(μ t : Measure ℝ)))) := by
  apply tendsto_integral_of_dominated_convergence (fun t => |β t| * ‖f‖)
  · intro n
    exact (hβ.mul ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
      (hμn n))).aestronglyMeasurable
  · exact (hβ.abs.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  · intro n
    exact ae_of_all _ (fun t => by
      rw [norm_mul,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using norm_integral_le_of_norm_le_const (μ := (μn n t : Measure ℝ))
        (f := f) (C := ‖f‖) (ae_of_all _ f.norm_coe_le_norm))
  · exact hlim.mono (fun t ht =>
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) f).const_mul (β t))

end
end LSV
