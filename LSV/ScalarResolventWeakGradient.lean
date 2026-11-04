import LSV.ScalarResolventCoercivity

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Green identity in the other variable of the one-sided kernel. -/
theorem scalarResolventFeature_column_green (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (s : ℝ) :
    (∫ x, scalarResolventFeature x s * (φ x - deriv φ x)) = φ s := by
  let F := fun x => Real.exp (s-x) * φ x
  have hFs : ContDiff ℝ ∞ F :=
    ((contDiff_const.sub contDiff_id).exp).mul hφ
  have hFk : HasCompactSupport F := hk.mul_left
  have hd (x : ℝ) : deriv F x = Real.exp (s-x) * (deriv φ x - φ x) := by
    have hh := (((hasDerivAt_id x).const_sub s).exp).mul
      (hφ.differentiable (by simp) x).hasDerivAt
    change HasDerivAt F (Real.exp (s-x) * (-1) * φ x + Real.exp (s-x) * deriv φ x) x at hh
    rw [hh.deriv]
    ring
  have he : (fun x => scalarResolventFeature x s * (φ x - deriv φ x)) =
      (Ici s).indicator (fun x => -deriv F x) := by
    funext x
    by_cases hx : s ≤ x
    · simp only [scalarResolventFeature, ite_eq_left hx,
        indicator_of_mem (show x ∈ Ici s from hx), hd]
      ring
    · simp only [scalarResolventFeature, ite_eq_right hx, zero_mul,
        indicator_of_notMem (show x ∉ Ici s from hx)]
  rw [he, integral_indicator measurableSet_Ici, integral_neg,
    integral_Ici_eq_integral_Ioi,
    HasCompactSupport.integral_Ioi_deriv_eq (hFs.of_le (by simp)) hFk]
  simp [F]

/-- Fubini for the one-sided resolvent applied to any L1 function and
paired with an L1 test. The kernel bound handles both infinite domains. -/
theorem scalarResolventFeature_convolution_pairing (f φ : ℝ → ℝ)
    (hf : Integrable f) (hφ : Integrable φ) :
    (∫ x, (∫ s, scalarResolventFeature x s * f s) * φ x) =
      ∫ s, f s * (∫ x, scalarResolventFeature x s * φ x) := by
  let F := fun z : ℝ × ℝ => scalarResolventFeature z.2 z.1 * f z.1 * φ z.2
  have hm : AEStronglyMeasurable F (volume.prod volume) :=
    ((scalarResolventFeature_measurable.comp measurable_swap).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_fst).mul hφ.aestronglyMeasurable.comp_snd
  have hi : Integrable F (volume.prod volume) := by
    apply (hf.norm.mul_prod hφ.norm).mono' hm
    exact ae_of_all _ (fun z => by
      change ‖scalarResolventFeature z.2 z.1 * f z.1 * φ z.2‖ ≤ ‖f z.1‖ * ‖φ z.2‖
      rw [norm_mul, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (scalarResolventFeature_bounds _ _).1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (scalarResolventFeature_bounds _ _).2) (norm_nonneg _))
  calc
    _ = ∫ x, (∫ s, F (s,x)) := by simp only [F, integral_mul_const]
    _ = ∫ s, (∫ x, F (s,x)) := (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun s => by
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by dsimp [F]; ring))

/-- The first derivative of the actual potential is G - u. Both u and
G come from the same probability law, rather than separately supplied fields. -/
theorem scalarResolventPotential_first_green (μ : ProbabilityMeasure ℝ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, scalarResolventPotential μ x * (φ x - deriv φ x)) =
      ∫ x, scalarResolventFeaturePotential μ x * φ x := by
  have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have htest : Integrable (fun x => φ x - deriv φ x) :=
    (hφ.continuous.sub hd.continuous).integrable_of_hasCompactSupport (hk.sub hk.deriv)
  have he := scalarResolventFeature_convolution_pairing
    (scalarResolventFeaturePotential μ) (fun x => φ x - deriv φ x)
    (scalarResolventFeaturePotential_integrable_mass μ).1 htest
  simp_rw [(scalarResolventPotential_feature μ _).2,
    scalarResolventFeature_column_green φ hφ hk] at he
  exact he

def scalarResolventPotentialGradient (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  scalarResolventFeaturePotential μ x - scalarResolventPotential μ x

theorem scalarResolventPotentialGradient_memLp_two (μ : ProbabilityMeasure ℝ) :
    MemLp (scalarResolventPotentialGradient μ) 2 volume :=
  (scalarResolventFeaturePotential_memLp_two μ).sub (scalarResolventPotential_memLp_two μ)

theorem scalarResolventPotential_test_integrable (μ : ProbabilityMeasure ℝ)
    (φ : ℝ → ℝ) (hi : Integrable φ) :
    Integrable (fun x => scalarResolventPotential μ x * φ x) := by
  simpa only [mul_comm] using hi.mul_bdd
    (scalarResolventPotential_continuous μ).aestronglyMeasurable
    (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (scalarResolventPotential_bounds μ x).1]
      exact (scalarResolventPotential_bounds μ x).2))

/-- Distributional derivative identity on R, without any regularity
assumption on the original probability measure. -/
theorem scalarResolventPotential_weak_derivative (μ : ProbabilityMeasure ℝ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, scalarResolventPotential μ x * deriv φ x) =
      -(∫ x, scalarResolventPotentialGradient μ x * φ x) := by
  have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hk
  have hid : Integrable (deriv φ) := hd.continuous.integrable_of_hasCompactSupport hk.deriv
  have hu := scalarResolventPotential_test_integrable μ φ hi
  have hud := scalarResolventPotential_test_integrable μ (deriv φ) hid
  have hG := (scalarResolventFeaturePotential_pairing μ φ hi).1
  have he := scalarResolventPotential_first_green μ φ hφ hk
  simp only [mul_sub] at he
  rw [integral_sub hu hud] at he
  simp only [scalarResolventPotentialGradient, sub_mul]
  rw [integral_sub hG hu]
  linarith

end
end LSV
