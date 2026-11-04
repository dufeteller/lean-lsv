import LSV.ScalarResolventIntegrable

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A one-sided exponential factor of the scalar resolvent kernel. -/
def scalarResolventFeature (x s : ℝ) : ℝ :=
  if s ≤ x then Real.exp (s-x) else 0

theorem scalarResolventFeature_measurable :
    Measurable (fun z : ℝ × ℝ => scalarResolventFeature z.1 z.2) := by
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (Real.measurable_exp.comp (measurable_snd.sub measurable_fst)) measurable_const

theorem scalarResolventFeature_bounds (x s : ℝ) :
    0 ≤ scalarResolventFeature x s ∧ scalarResolventFeature x s ≤ 1 := by
  by_cases h : s ≤ x
  · simp only [scalarResolventFeature, ite_eq_left h]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (sub_nonpos.mpr h)⟩
  · simp only [scalarResolventFeature, ite_eq_right h, le_refl, zero_le_one, and_self]

theorem scalarResolventFeature_product (x y s : ℝ) :
    scalarResolventFeature x s * scalarResolventFeature y s =
      (Iic (min x y)).indicator (fun r => Real.exp (2*r) * Real.exp (-x-y)) s := by
  by_cases hx : s ≤ x <;> by_cases hy : s ≤ y
  · simp only [scalarResolventFeature, ite_eq_left hx, ite_eq_left hy,
      Set.indicator_of_mem (show s ∈ Iic (min x y) from le_min hx hy)]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · have hn : s ∉ Iic (min x y) := fun hh => hy (le_min_iff.mp hh).2
    simp only [scalarResolventFeature, ite_eq_left hx, ite_eq_right hy, mul_zero, indicator_of_notMem hn]
  · have hn : s ∉ Iic (min x y) := fun hh => hx (le_min_iff.mp hh).1
    simp only [scalarResolventFeature, ite_eq_right hx, ite_eq_left hy, zero_mul, indicator_of_notMem hn]
  · have hn : s ∉ Iic (min x y) := fun hh => hx (le_min_iff.mp hh).1
    simp only [scalarResolventFeature, ite_eq_right hx, ite_eq_right hy, zero_mul, indicator_of_notMem hn]

theorem scalarResolventFeature_product_integrable (x y : ℝ) :
    Integrable (fun s => scalarResolventFeature x s * scalarResolventFeature y s) := by
  simp_rw [scalarResolventFeature_product]
  apply (integrable_indicator_iff measurableSet_Iic).mpr
  exact (integrableOn_exp_mul_Iic (a := (2:ℝ)) (by norm_num) (min x y)).mul_const _

/-- Explicit Gram factorisation K(x-y)=∫g_x(s)g_y(s)ds. The exponential
integral and both cases of the minimum are evaluated, not assumed. -/
theorem scalarResolventKernel_feature_gram (x y : ℝ) :
    (∫ s, scalarResolventFeature x s * scalarResolventFeature y s) =
      scalarResolventKernel (x-y) := by
  simp_rw [scalarResolventFeature_product]
  rw [integral_indicator measurableSet_Iic, integral_mul_const,
    integral_exp_mul_Iic (a := (2:ℝ)) (by norm_num)]
  have he : 2 * min x y + (-x-y) = -|x-y| := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  unfold scalarResolventKernel
  calc
    Real.exp (2*min x y)/2 * Real.exp (-x-y) =
        (Real.exp (2*min x y) * Real.exp (-x-y))/2 := by ring
    _ = Real.exp (-|x-y|)/2 := by rw [← Real.exp_add, he]

/-- Features can also be averaged against singular probability measures. -/
theorem scalarResolventFeature_law_integrable (μ : ProbabilityMeasure ℝ) (s : ℝ) :
    Integrable (fun x => scalarResolventFeature x s) (μ : Measure ℝ) := by
  apply (integrable_const (1:ℝ)).mono'
    (scalarResolventFeature_measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    change ‖scalarResolventFeature x s‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
    exact (scalarResolventFeature_bounds _ _).2)

def scalarResolventFeaturePotential (μ : ProbabilityMeasure ℝ) (s : ℝ) : ℝ :=
  ∫ x, scalarResolventFeature x s ∂(μ : Measure ℝ)

theorem scalarResolventFeaturePotential_measurable (μ : ProbabilityMeasure ℝ) :
    StronglyMeasurable (scalarResolventFeaturePotential μ) :=
  scalarResolventFeature_measurable.stronglyMeasurable.integral_prod_left'

theorem scalarResolventFeaturePotential_bounds (μ : ProbabilityMeasure ℝ) (s : ℝ) :
    0 ≤ scalarResolventFeaturePotential μ s ∧ scalarResolventFeaturePotential μ s ≤ 1 := by
  refine ⟨integral_nonneg (fun x => (scalarResolventFeature_bounds x s).1), ?_⟩
  have h := integral_mono (scalarResolventFeature_law_integrable μ s) (integrable_const (1:ℝ))
    (fun x => (scalarResolventFeature_bounds x s).2)
  simpa [scalarResolventFeaturePotential] using h

end
end LSV
