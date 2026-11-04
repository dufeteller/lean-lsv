import LSV.ScalarResolventDensityTime

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarResolventAdjoint_weighted_integrable (f : ℝ → ℝ) (hf : Integrable f) :
    Integrable (fun z : ℝ × ℝ => scalarResolventFeature z.1 z.2*f z.1) (volume.prod volume) := by
  apply (integrable_prod_iff
    (scalarResolventFeature_measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst)).mpr
  refine ⟨ae_of_all _ (fun y => (scalarResolventFeature_row_integrable_mass y).1.mul_const (f y)),?_⟩
  have he (y : ℝ) : (∫ x, ‖scalarResolventFeature y x*f y‖)=‖f y‖ := by
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
    rw [integral_mul_const,(scalarResolventFeature_row_integrable_mass y).2,one_mul]
  change Integrable (fun y => ∫ x, ‖scalarResolventFeature y x*f y‖) volume
  simpa only [he] using hf.norm

/-- L1 contraction on the whole line, from the computed row mass. -/
theorem scalarResolventAdjoint_L1 (f : ℝ → ℝ) (hf : Integrable f) :
    Integrable (scalarResolventAdjoint f) ∧
      (∫ x, ‖scalarResolventAdjoint f x‖)≤∫ x,‖f x‖ := by
  have hK := scalarResolventAdjoint_weighted_integrable f hf
  have hG : Integrable (scalarResolventAdjoint f) := hK.integral_prod_right
  refine ⟨hG,?_⟩
  have hh := integral_mono hG.norm hK.integral_norm_prod_right
    (fun x => norm_integral_le_integral_norm (fun y => scalarResolventFeature y x*f y))
  have he : (∫ x,∫ y, ‖scalarResolventFeature y x*f y‖)=∫ y,‖f y‖ := by
    rw [← integral_integral_swap hK.norm]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => by
      dsimp only
      simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
      rw [integral_mul_const,(scalarResolventFeature_row_integrable_mass y).2,one_mul])
  exact hh.trans_eq he

theorem scalarResolventTimeField_L1 (f : ℝ → ℝ) (hf : Integrable f) :
    Integrable (scalarResolventTimeField f) ∧
      (∫ x, ‖scalarResolventTimeField f x‖)≤∫ x,‖f x‖ := by
  obtain ⟨hG,hb⟩ := scalarResolventAdjoint_L1 f hf
  have hi : Integrable (scalarResolventTimeField f) := (hG.sub hf).div_const 2
  refine ⟨hi,?_⟩
  have hh := integral_mono hi.norm ((hG.norm.add hf.norm).div_const 2) (fun x => by
    change ‖(scalarResolventAdjoint f x-f x)/2‖≤(‖scalarResolventAdjoint f x‖+‖f x‖)/2
    rw [norm_div,show ‖(2:ℝ)‖=2 by norm_num]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num))
  simp only [Pi.add_apply] at hh
  rw [integral_div,integral_add hG.norm hf.norm] at hh
  linarith

theorem scalarResolventTimeField_spacetime_L1 (f : ℝ × ℝ → ℝ)
    (τ : Measure ℝ) [SFinite τ] (hf : Measurable f)
    (hi : Integrable f (τ.prod volume)) :
    Integrable (fun z : ℝ × ℝ => scalarResolventTimeField (fun y => f (z.1,y)) z.2)
      (τ.prod volume) := by
  have hm := scalarResolventTimeField_joint_measurable f hf
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨hi.prod_right_ae.mono (fun t ht => (scalarResolventTimeField_L1 _ ht).1),?_⟩
  apply hi.integral_norm_prod_left.mono'
    (hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
  filter_upwards [hi.prod_right_ae] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
  exact (scalarResolventTimeField_L1 _ ht).2

end
end LSV
