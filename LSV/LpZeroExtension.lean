import LSV.LpFunctionalRepresentation

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Set Ω) (hA : MeasurableSet A)

/-- Zero extension is an isometry from the restricted Lq space. No boundary
weak derivative is claimed: this map is only used to restrict functionals. -/
def lpZeroExtension : Lp ℝ q (μ.restrict A) →ₗᵢ[ℝ] Lp ℝ q μ where
  toFun f := ((memLp_indicator_iff_restrict hA).mpr (Lp.memLp f)).toLp (A.indicator f)
  map_add' f g := by
    apply Lp.ext
    have ha := (ae_restrict_iff' hA).mp (Lp.coeFn_add f g)
    filter_upwards [ha,
      ((memLp_indicator_iff_restrict hA).mpr (Lp.memLp (f+g))).coeFn_toLp,
      ((memLp_indicator_iff_restrict hA).mpr (Lp.memLp f)).coeFn_toLp,
      ((memLp_indicator_iff_restrict hA).mpr (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_add (((memLp_indicator_iff_restrict hA).mpr (Lp.memLp f)).toLp _)
        (((memLp_indicator_iff_restrict hA).mpr (Lp.memLp g)).toLp _)] with z hz h1 h2 h3 h4
    rw [h1,h4]
    simp only [Pi.add_apply]
    rw [h2,h3]
    by_cases h:z∈A
    · simp only [indicator_of_mem h]
      exact hz h
    · simp only [indicator_of_notMem h,add_zero]
  map_smul' c f := by
    apply Lp.ext
    have ha := (ae_restrict_iff' hA).mp (Lp.coeFn_smul c f)
    filter_upwards [ha,
      ((memLp_indicator_iff_restrict hA).mpr (Lp.memLp (c • f))).coeFn_toLp,
      ((memLp_indicator_iff_restrict hA).mpr (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul c (((memLp_indicator_iff_restrict hA).mpr (Lp.memLp f)).toLp _)] with z hz h1 h2 h3
    simp only [RingHom.id_apply]
    rw [h1,h3]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [h2]
    by_cases h:z∈A
    · simp only [indicator_of_mem h]
      exact hz h
    · simp only [indicator_of_notMem h,mul_zero]
  norm_map' f := by
    change ‖((memLp_indicator_iff_restrict hA).mpr (Lp.memLp f)).toLp (A.indicator f)‖ = ‖f‖
    rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hA]
    exact Lp.norm_def f |>.symm

/-- The zero extension has exactly its indicated representative. -/
theorem lpZeroExtension_coeFn (f : Lp ℝ q (μ.restrict A)) :
    ⇑(lpZeroExtension μ q A hA f) =ᵐ[μ] A.indicator (fun z=>f z) :=
  ((memLp_indicator_iff_restrict hA).mpr (Lp.memLp f)).coeFn_toLp

/-- Restrict a bounded global functional to a finite-measure region without
increasing its norm. -/
def lpFunctionalRestriction (Λ : Lp ℝ q μ →L[ℝ] ℝ) :
    Lp ℝ q (μ.restrict A) →L[ℝ] ℝ :=
  Λ.comp (lpZeroExtension μ q A hA).toContinuousLinearMap

theorem lpFunctionalRestriction_norm_le (Λ : Lp ℝ q μ →L[ℝ] ℝ) :
    ‖lpFunctionalRestriction μ q A hA Λ‖ ≤ ‖Λ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖Λ (lpZeroExtension μ q A hA f)‖≤_
  simpa only [LinearIsometry.norm_map] using Λ.le_opNorm (lpZeroExtension μ q A hA f)

end
end LSV
