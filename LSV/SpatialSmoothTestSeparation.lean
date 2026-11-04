import LSV.WeakLocalization
import LSV.ScalarSmoothTestSeparation

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction CompactlySupported
set_option autoImplicit false
namespace LSV
noncomputable section

abbrev SpatialSmoothCompactTest :=
  {f : (ℝ×ℝ)→ᵇℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f}

theorem spatial_compact_test_smooth_approximation (f : C_c(ℝ×ℝ,ℝ))
    (ε : ℝ) (hε : 0<ε) :
    ∃ g : SpatialSmoothCompactTest,∀ x,|g.1 x-f x|<ε := by
  obtain ⟨χ,hχb,hχone⟩:=exists_smooth_cutoff_for_compact (tsupport (f : ℝ×ℝ→ℝ)) f.hasCompactSupport
  have hc : ∀ x,χ x*f x=f x:=by
    intro x
    by_cases hx : f x=0
    · simp [hx]
    have hh : χ x=1:=(hχone x (subset_closure hx)).eq_of_nhds
    rw [hh,one_mul]
  obtain ⟨g,hg,ha⟩:=(f.hasCompactSupport.uniformContinuous_of_continuous f.continuous).exists_contDiff_dist_le hε
  have hgs : ContDiff ℝ ∞ (fun x=>χ x*g x):=χ.property.1.mul hg
  have hgk : HasCompactSupport (fun x=>χ x*g x):=χ.property.2.mul_right
  obtain ⟨B,hB⟩:=hgs.continuous.bounded_above_of_compact_support hgk
  let G : (ℝ×ℝ)→ᵇℝ:=BoundedContinuousFunction.ofNormedAddCommGroup (fun x=>χ x*g x) hgs.continuous B hB
  refine ⟨⟨G,hgs,hgk⟩,?_⟩
  intro x
  change |χ x*g x-f x|<ε
  rw [←hc x,←mul_sub,abs_mul,abs_of_nonneg (hχb x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hχb x).2).trans_lt
    (by simpa only [Real.dist_eq] using ha x)

theorem spatial_probability_integral_distance_bound (μ : ProbabilityMeasure (ℝ×ℝ))
    (f g : (ℝ×ℝ)→ᵇℝ) (ε : ℝ) (h : ∀ x,|f x-g x|≤ε) :
    |(∫ x,f x ∂(μ : Measure (ℝ×ℝ)))-(∫ x,g x ∂(μ : Measure (ℝ×ℝ)))|≤ε := by
  rw [←integral_sub (f.integrable _) (g.integrable _),←Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ:=(μ : Measure (ℝ×ℝ)))
    (f:=fun x=>f x-g x) (C:=ε) (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using h x))

/-- Smooth compact tests separate joint probability laws without densities
or moments. -/
theorem spatial_probability_eq_of_smooth_compact_moments (μ ν : ProbabilityMeasure (ℝ×ℝ))
    (h : ∀ f : SpatialSmoothCompactTest,
      (∫ x,f.1 x ∂(μ : Measure (ℝ×ℝ)))=∫ x,f.1 x ∂(ν : Measure (ℝ×ℝ))) : μ=ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply eq_of_abs_sub_le_all
  intro ε hε
  obtain ⟨g,hg⟩:=spatial_compact_test_smooth_approximation f (ε/2) (half_pos hε)
  let F : (ℝ×ℝ)→ᵇℝ:=f.toBoundedContinuousFunction
  have hμ:=spatial_probability_integral_distance_bound μ g.1 F (ε/2) (fun x=>(hg x).le)
  have hν:=spatial_probability_integral_distance_bound ν g.1 F (ε/2) (fun x=>(hg x).le)
  rw [h g] at hμ
  have ht:=abs_sub_le (∫ x,F x ∂(μ : Measure (ℝ×ℝ)))
    (∫ x,g.1 x ∂(ν : Measure (ℝ×ℝ))) (∫ x,F x ∂(ν : Measure (ℝ×ℝ)))
  rw [abs_sub_comm] at hμ
  change |(∫ x,F x ∂(μ : Measure (ℝ×ℝ)))-(∫ x,F x ∂(ν : Measure (ℝ×ℝ)))|≤ε
  exact ht.trans ((add_le_add hμ hν).trans_eq (add_halves ε))

end
end LSV
