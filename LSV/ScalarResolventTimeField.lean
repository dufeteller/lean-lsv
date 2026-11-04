import LSV.ScalarResolventTestEquation
import LSV.ScalarResolventDensityDerivatives

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The adjoint one-sided resolvent. Its orientation is the same as that
of `scalarResolventFeaturePotential`, now applied to an integrable flux. -/
def scalarResolventAdjoint (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, scalarResolventFeature y x*f y

theorem scalarResolventFeature_reflect (x y : ℝ) :
    scalarResolventFeature x y = scalarResolventFeature (-y) (-x) := by
  simp only [scalarResolventFeature, neg_le_neg_iff]
  congr 1
  congr 1
  ring

theorem scalarResolventAdjoint_reflect (f : ℝ → ℝ) (x : ℝ) :
    scalarResolventAdjoint f x = ∫ y, scalarResolventFeature (-x) y*f (-y) := by
  unfold scalarResolventAdjoint
  rw [← integral_neg_eq_self (fun y => scalarResolventFeature y x*f y)]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    dsimp only
    rw [scalarResolventFeature_reflect (-y) x, neg_neg])

/-- The adjoint has the same L2 contraction bound, by reflection of the
already verified one-sided kernel. Lebesgue measure on R is not finite. -/
theorem scalarResolventAdjoint_square_contraction (f : ℝ → ℝ)
    (hf : Integrable f) (hs : Integrable (fun y => f y^2)) :
    Integrable (fun x => (scalarResolventAdjoint f x)^2) ∧
      (∫ x, (scalarResolventAdjoint f x)^2) ≤ ∫ y, f y^2 := by
  have hh := scalarResolventFeature_square_contraction (fun y => f (-y)) hf.comp_neg hs.comp_neg
  have he (x : ℝ) := scalarResolventAdjoint_reflect f x
  refine ⟨?_, ?_⟩
  · simpa only [he] using hh.1.comp_neg
  · simp_rw [he]
    rw [show (∫ x, (∫ y, scalarResolventFeature (-x) y*f (-y))^2) =
      ∫ x, (∫ y, scalarResolventFeature x y*f (-y))^2 from
        integral_neg_eq_self (fun x => (∫ y, scalarResolventFeature x y*f (-y))^2) volume]
    have hneg : (∫ y, f (-y)^2) = ∫ y, f y^2 := integral_neg_eq_self (fun y => f y^2) volume
    exact hh.2.trans_eq hneg

/-- The multiplier in the tested scalar generator is the adjoint of the
explicit time field. This identity fixes the sign of the price drift. -/
theorem scalarResolventTest_first_order (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (y : ℝ) :
    scalarResolventTest φ y-scalarResolventTest (deriv φ) y =
      ∫ x, scalarResolventFeature y x*φ x := by
  have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hk
  have hid : Integrable (deriv φ) volume := hd.continuous.integrable_of_hasCompactSupport hk.deriv
  have he := scalarResolventPotential_first_green (diracProba y) φ hφ hk
  simp only [mul_sub] at he
  rw [integral_sub (scalarResolventPotential_test_integrable _ _ hi)
    (scalarResolventPotential_test_integrable _ _ hid),
    ← scalarResolventTest_duality (diracProba y) φ hφ.continuous hi,
    ← scalarResolventTest_duality (diracProba y) (deriv φ) hd.continuous hid] at he
  simp_rw [scalarResolventFeaturePotential_dirac] at he
  change (∫ x, scalarResolventTest φ x ∂Measure.dirac y) -
    (∫ x, scalarResolventTest (deriv φ) x ∂Measure.dirac y) = _ at he
  simpa only [integral_dirac] using he

/-- Fubini for the explicit adjoint field against an L1 test. -/
theorem scalarResolventAdjoint_pairing (f φ : ℝ → ℝ)
    (hf : Integrable f) (hφ : Integrable φ) :
    (∫ x, scalarResolventAdjoint f x*φ x) =
      ∫ y, f y*(∫ x, scalarResolventFeature y x*φ x) := by
  let F := fun z : ℝ × ℝ => scalarResolventFeature z.1 z.2*f z.1*φ z.2
  have hm : AEStronglyMeasurable F (volume.prod volume) :=
    (scalarResolventFeature_measurable.aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_fst).mul hφ.aestronglyMeasurable.comp_snd
  have hF : Integrable F (volume.prod volume) := by
    apply (hf.norm.mul_prod hφ.norm).mono' hm
    exact ae_of_all _ (fun z => by
      change ‖scalarResolventFeature z.1 z.2*f z.1*φ z.2‖ ≤ ‖f z.1‖*‖φ z.2‖
      rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (scalarResolventFeature_bounds _ _).2) (norm_nonneg _))
  calc
    _ = ∫ x, ∫ y, F (y,x) := by simp only [scalarResolventAdjoint,F,integral_mul_const]
    _ = ∫ y, ∫ x, F (y,x) := (integral_integral_swap hF).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun y => by
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by dsimp [F]; ring))

/-- Explicit candidate time derivative of the scalar potential. The input
is the actual price flux a p, without a derivative of a or p. -/
def scalarResolventTimeField (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (scalarResolventAdjoint f x-f x)/2

theorem scalarResolventTimeField_memLp_two (f : ℝ → ℝ)
    (hf : Integrable f) (hf2 : MemLp f 2 volume) :
    MemLp (scalarResolventTimeField f) 2 volume := by
  have hs := (memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2
  have hc := scalarResolventAdjoint_square_contraction f hf hs
  have hm : AEStronglyMeasurable (scalarResolventAdjoint f) volume := by
    exact ((scalarResolventFeature_measurable.comp measurable_swap).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_snd).integral_prod_right'
  have hG : MemLp (scalarResolventAdjoint f) 2 volume :=
    (memLp_two_iff_integrable_sq hm).mpr hc.1
  change MemLp (fun x => (scalarResolventAdjoint f x-f x)/2) 2 volume
  simpa only [div_eq_mul_inv, mul_comm, Pi.sub_apply] using
    (hG.sub hf2).const_mul ((2:ℝ)⁻¹)

theorem scalarResolventAdjoint_bound (f : ℝ → ℝ) (hf : Integrable f) (x : ℝ) :
    |scalarResolventAdjoint f x| ≤ ∫ y, |f y| := by
  have hh := norm_integral_le_of_norm_le hf.norm (ae_of_all _ (fun y => show
      ‖scalarResolventFeature y x*f y‖ ≤ ‖f y‖ from by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (scalarResolventFeature_bounds _ _).2))
  simpa only [scalarResolventAdjoint,Real.norm_eq_abs] using hh

theorem scalarResolventAdjoint_test_integrable (f φ : ℝ → ℝ)
    (hf : Integrable f) (hφ : Integrable φ) :
    Integrable (fun x => scalarResolventAdjoint f x*φ x) := by
  have hm : AEStronglyMeasurable (scalarResolventAdjoint f) volume :=
    ((scalarResolventFeature_measurable.comp measurable_swap).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_snd).integral_prod_right'
  simpa only [mul_comm] using hφ.mul_bdd hm
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using scalarResolventAdjoint_bound f hf x))

/-- Identifies the source against every compact smooth test with the
explicit time field. All changes in integration order are proved. -/
theorem scalarResolventTimeField_pairing (f φ : ℝ → ℝ)
    (hf : Integrable f) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, scalarResolventTimeField f x*φ x) =
      ∫ y, f y/2*(scalarResolventTest φ y-φ y-scalarResolventTest (deriv φ) y) := by
  have hi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hk
  have hGφ := scalarResolventAdjoint_test_integrable f φ hf hi
  have hfφ := scalar_integrable_compact_product f φ hf hφ.continuous hk
  have hG : Integrable (fun y => f y*(∫ x, scalarResolventFeature y x*φ x)) := by
    apply (hf.norm.mul_const (∫ x, |φ x|)).mono'
      (hf.aestronglyMeasurable.mul
        ((scalarResolventFeature_measurable.aestronglyMeasurable.mul
          hi.aestronglyMeasurable.comp_snd).integral_prod_right'))
    exact ae_of_all _ (fun y => by
      change ‖f y*(∫ x,scalarResolventFeature y x*φ x)‖ ≤ ‖f y‖*(∫ x,|φ x|)
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hh := norm_integral_le_of_norm_le hi.norm (ae_of_all _ (fun x => show
          ‖scalarResolventFeature y x*φ x‖ ≤ ‖φ x‖ from by
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (scalarResolventFeature_bounds _ _).2))
      simpa only [Real.norm_eq_abs] using hh)
  have he : (fun x => scalarResolventTimeField f x*φ x) =
      (fun x => (scalarResolventAdjoint f x*φ x-f x*φ x)/2) := by
    funext x
    dsimp [scalarResolventTimeField]
    ring
  rw [he,integral_div,integral_sub hGφ hfφ,scalarResolventAdjoint_pairing f φ hf hi]
  rw [← integral_sub hG hfφ,← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    dsimp only
    rw [← scalarResolventTest_first_order φ hφ hk y]
    ring)

end
end LSV
