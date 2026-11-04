import LSV.ScalarResolventDefinite

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarResolventFeature_row (x : ℝ) :
    (fun s => scalarResolventFeature x s) =
      (Iic x).indicator (fun s => Real.exp s * Real.exp (-x)) := by
  funext s
  by_cases h : s ≤ x
  · simp only [scalarResolventFeature, ite_eq_left h, indicator_of_mem (show s ∈ Iic x from h), Real.exp_sub,
      Real.exp_neg, div_eq_mul_inv]
  · simp only [scalarResolventFeature, ite_eq_right h, indicator_of_notMem (show s ∉ Iic x from h)]

theorem scalarResolventFeature_row_integrable_mass (x : ℝ) :
    Integrable (scalarResolventFeature x) ∧ (∫ s, scalarResolventFeature x s) = 1 := by
  have hi : Integrable ((Iic x).indicator (fun s => Real.exp s * Real.exp (-x))) :=
    (integrable_indicator_iff measurableSet_Iic).mpr
      ((integrableOn_exp_Iic x).mul_const _)
  constructor
  · exact hi.congr (ae_of_all _ (fun s => (congrFun (scalarResolventFeature_row x) s).symm))
  · rw [scalarResolventFeature_row, integral_indicator measurableSet_Iic, integral_mul_const, integral_exp_Iic,
      ← Real.exp_add]
    simp

theorem scalarResolventFeature_column (s : ℝ) :
    (fun x => scalarResolventFeature x s) =
      (Ici s).indicator (fun x => Real.exp (-x) * Real.exp s) := by
  funext x
  by_cases h : s ≤ x
  · simp only [scalarResolventFeature, ite_eq_left h, indicator_of_mem (show x ∈ Ici s from h)]
    rw [← Real.exp_add]
    congr 1
    ring
  · simp only [scalarResolventFeature, ite_eq_right h, indicator_of_notMem (show x ∉ Ici s from h)]

theorem scalarResolventFeature_column_integrable_mass (s : ℝ) :
    Integrable (fun x => scalarResolventFeature x s) ∧
      (∫ x, scalarResolventFeature x s) = 1 := by
  rw [scalarResolventFeature_column]
  constructor
  · apply (integrable_indicator_iff measurableSet_Ici).mpr
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    exact (integrableOn_exp_neg_Ioi s).mul_const _
  · rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_mul_const, integral_exp_neg_Ioi, ← Real.exp_add]
    simp

/-- The averaged feature has mass one, including for singular input laws. -/
theorem scalarResolventFeaturePotential_integrable_mass (μ : ProbabilityMeasure ℝ) :
    Integrable (scalarResolventFeaturePotential μ) ∧
      (∫ s, scalarResolventFeaturePotential μ s) = 1 := by
  let F := fun z : ℝ × ℝ => scalarResolventFeature z.1 z.2
  have hinner (x : ℝ) : (∫ s, ‖F (x,s)‖) = 1 := by
    simp only [F, Real.norm_eq_abs, abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
    exact (scalarResolventFeature_row_integrable_mass x).2
  have hFi : Integrable F ((μ : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff scalarResolventFeature_measurable.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => (scalarResolventFeature_row_integrable_mass x).1), ?_⟩
    have he : (fun x => ∫ s, ‖F (x,s)‖) = fun _ => (1:ℝ) := funext hinner
    rw [he]
    exact integrable_const _
  refine ⟨hFi.integral_prod_right, ?_⟩
  calc
    (∫ s, scalarResolventFeaturePotential μ s) =
        ∫ x, (∫ s, scalarResolventFeature x s) ∂(μ : Measure ℝ) :=
      (integral_integral_swap hFi).symm
    _ = 1 := by simp_rw [(scalarResolventFeature_row_integrable_mass _).2]; simp

/-- Fubini for a feature potential and an arbitrary L1 test on R.
The bound by one proves all product integrability requirements. -/
theorem scalarResolventFeaturePotential_pairing (μ : ProbabilityMeasure ℝ)
    (φ : ℝ → ℝ) (hi : Integrable φ) :
    Integrable (fun s => scalarResolventFeaturePotential μ s * φ s) ∧
      (∫ s, scalarResolventFeaturePotential μ s * φ s) =
        ∫ x, (∫ s, scalarResolventFeature x s * φ s) ∂(μ : Measure ℝ) := by
  let F := fun z : ℝ × ℝ => scalarResolventFeature z.1 z.2 * φ z.2
  have hm : AEStronglyMeasurable F ((μ : Measure ℝ).prod volume) :=
    scalarResolventFeature_measurable.aestronglyMeasurable.mul
      (hi.aestronglyMeasurable.comp_snd)
  have hFi : Integrable F ((μ : Measure ℝ).prod volume) := by
    apply (hi.norm.comp_snd (μ : Measure ℝ)).mono' hm
    exact ae_of_all _ (fun z => by
      change ‖scalarResolventFeature z.1 z.2 * φ z.2‖ ≤ ‖φ z.2‖
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (scalarResolventFeature_bounds _ _).2)
  have he (s : ℝ) : (∫ x, F (x,s) ∂(μ : Measure ℝ)) =
      scalarResolventFeaturePotential μ s * φ s := by
    change (∫ x, scalarResolventFeature x s * φ s ∂(μ : Measure ℝ)) =
      (∫ x, scalarResolventFeature x s ∂(μ : Measure ℝ)) * φ s
    rw [integral_mul_const]
  refine ⟨?_, ?_⟩
  · simpa only [he] using hFi.integral_prod_right
  · calc
      _ = ∫ s, (∫ x, F (x,s) ∂(μ : Measure ℝ)) := by simp_rw [he]
      _ = _ := (integral_integral_swap hFi).symm

/-- First-order Green identity for the feature. The boundary term at x is
computed by the ordinary fundamental theorem for a compactly supported
exponential primitive. -/
theorem scalarResolventFeature_green (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (x : ℝ) :
    (∫ s, scalarResolventFeature x s * (φ s + deriv φ s)) = φ x := by
  let F := fun s => Real.exp (s-x) * φ s
  have hFs : ContDiff ℝ ∞ F :=
    ((contDiff_id.sub contDiff_const).exp).mul hφ
  have hFk : HasCompactSupport F := hk.mul_left
  have hd (s : ℝ) : deriv F s = Real.exp (s-x) * (φ s + deriv φ s) := by
    have hh := (((hasDerivAt_id s).sub_const x).exp).mul
      (hφ.differentiable (by simp) s).hasDerivAt
    change HasDerivAt F (Real.exp (s-x) * 1 * φ s + Real.exp (s-x) * deriv φ s) s at hh
    rw [hh.deriv]
    ring
  have he : (fun s => scalarResolventFeature x s * (φ s + deriv φ s)) =
      (Iic x).indicator (deriv F) := by
    funext s
    by_cases hs : s ≤ x
    · simp only [scalarResolventFeature, ite_eq_left hs, indicator_of_mem (show s ∈ Iic x from hs), hd]
    · simp only [scalarResolventFeature, ite_eq_right hs, zero_mul, indicator_of_notMem (show s ∉ Iic x from hs)]
  rw [he, integral_indicator measurableSet_Iic,
    HasCompactSupport.integral_Iic_deriv_eq (hFs.of_le (by simp)) hFk]
  simp [F]

/-- The same feature computed from the law satisfies G' = G - μ in
distributions. This does not assume a density for μ. -/
theorem scalarResolventFeaturePotential_green (μ : ProbabilityMeasure ℝ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ s, scalarResolventFeaturePotential μ s * (φ s + deriv φ s)) =
      ∫ x, φ x ∂(μ : Measure ℝ) := by
  have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hi : Integrable (fun s => φ s + deriv φ s) :=
    (hφ.continuous.add hd.continuous).integrable_of_hasCompactSupport (hk.add hk.deriv)
  rw [(scalarResolventFeaturePotential_pairing μ _ hi).2]
  apply integral_congr_ae
  exact ae_of_all _ (scalarResolventFeature_green φ hφ hk)

end
end LSV
