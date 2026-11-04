import LSV.ScalarTightnessCutoff
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction CompactlySupported
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Smooth compact tests are bundled only for the compactness argument.
Their regularity is a property of tests, not of the original coefficients. -/
abbrev ScalarSmoothCompactTest :=
  {f : ℝ →ᵇ ℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f}

/-- Uniform approximation of a continuous compact test by a smooth compact
test on the entire line. No measure or moment bound enters this construction. -/
theorem scalar_compact_test_smooth_approximation (f : C_c(ℝ,ℝ))
    (ε : ℝ) (hε : 0<ε) :
    ∃ g : ScalarSmoothCompactTest, ∀ x, |g.1 x-f x|<ε := by
  obtain ⟨R,hR,hb⟩ := f.hasCompactSupport.isBounded.exists_pos_norm_lt
  obtain ⟨m,hm⟩ := exists_nat_gt R
  let χ := coefficientFactorCutoff m
  have hc : ∀ x, χ x*f x=f x := by
    intro x
    by_cases hx : f x=0
    · simp [hx]
    have hr := hb x (subset_closure hx)
    have he : χ x=1 := χ.one_of_mem_closedBall (by
      change dist x 0≤(m:ℝ)+1
      rw [dist_zero_right,Real.norm_eq_abs]
      rw [Real.norm_eq_abs] at hr
      linarith)
    rw [he,one_mul]
  obtain ⟨g,hg,ha⟩ :=
    (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous).exists_contDiff_dist_le hε
  have hgs : ContDiff ℝ ∞ (fun x => χ x*g x) := χ.contDiff.mul hg
  have hgk : HasCompactSupport (fun x => χ x*g x) := χ.hasCompactSupport.mul_right
  obtain ⟨B,hB⟩ := hgs.continuous.bounded_above_of_compact_support hgk
  let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => χ x*g x) hgs.continuous B hB
  refine ⟨⟨G,hgs,hgk⟩,fun x => ?_⟩
  change |χ x*g x-f x|<ε
  rw [← hc x,← mul_sub,abs_mul,abs_of_nonneg χ.nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans_lt
    (by simpa only [Real.dist_eq] using ha x)

theorem scalar_probability_integral_distance_bound (μ : ProbabilityMeasure ℝ)
    (f g : ℝ →ᵇ ℝ) (ε : ℝ) (h : ∀ x, |f x-g x|≤ε) :
    |(∫ x,f x ∂(μ : Measure ℝ))-(∫ x,g x ∂(μ : Measure ℝ))|≤ε := by
  rw [← integral_sub (f.integrable _) (g.integrable _),← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const
    (μ := (μ : Measure ℝ)) (f := fun x => f x-g x) (C := ε)
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using h x))

/-- Smooth compact moments separate arbitrary probability measures on R.
In particular, no densities or finite moments are required. -/
theorem scalar_probability_eq_of_smooth_compact_moments
    (μ ν : ProbabilityMeasure ℝ)
    (h : ∀ f : ScalarSmoothCompactTest,
      (∫ x,f.1 x ∂(μ : Measure ℝ))=∫ x,f.1 x ∂(ν : Measure ℝ)) : μ=ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply eq_of_abs_sub_le_all
  intro ε hε
  obtain ⟨g,hg⟩ := scalar_compact_test_smooth_approximation f (ε/2) (half_pos hε)
  let F : ℝ →ᵇ ℝ := f.toBoundedContinuousFunction
  have hμ := scalar_probability_integral_distance_bound μ g.1 F (ε/2) (fun x => (hg x).le)
  have hν := scalar_probability_integral_distance_bound ν g.1 F (ε/2) (fun x => (hg x).le)
  rw [h g] at hμ
  have ht := abs_sub_le (∫ x,F x ∂(μ : Measure ℝ)) (∫ x,g.1 x ∂(ν : Measure ℝ))
    (∫ x,F x ∂(ν : Measure ℝ))
  rw [abs_sub_comm] at hμ
  change |(∫ x,F x ∂(μ : Measure ℝ))-(∫ x,F x ∂(ν : Measure ℝ))|≤ε
  exact ht.trans ((add_le_add hμ hν).trans_eq (add_halves ε))

end
end LSV
