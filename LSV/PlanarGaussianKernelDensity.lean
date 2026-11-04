import LSV.PlanarGaussianTransition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- The triangular Gaussian density, written as a marginal density times
the conditional density of the second coordinate. -/
def planarTriangularGaussianDensity (mx my a b c : ℝ) (y : ℝ × ℝ) : ℝ :=
  gaussianPDFReal mx (a ^ 2).toNNReal y.1 *
    gaussianPDFReal (my + b * ((y.1 - mx) / a)) (c ^ 2).toNNReal y.2

theorem planarTriangularGaussianDensity_measurable (mx my a b c : ℝ) :
    Measurable (planarTriangularGaussianDensity mx my a b c) := by
  unfold planarTriangularGaussianDensity gaussianPDFReal
  fun_prop

theorem planarTriangularGaussianDensity_nonnegative (mx my a b c : ℝ) (y : ℝ × ℝ) :
    0 ≤ planarTriangularGaussianDensity mx my a b c y :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

theorem planarTriangularGaussianDensity_positive (mx my a b c : ℝ)
    (ha : a ≠ 0) (hc : c ≠ 0) (y : ℝ × ℝ) :
    0 < planarTriangularGaussianDensity mx my a b c y := by
  have hav : (a ^ 2).toNNReal ≠ 0 := by positivity
  have hcv : (c ^ 2).toNNReal ≠ 0 := by positivity
  exact mul_pos (gaussianPDFReal_pos _ _ _ hav) (gaussianPDFReal_pos _ _ _ hcv)

/-- Scalar affine transport, including a negative scale. -/
theorem standardGaussian_affine_scale_map (m a : ℝ) :
    (gaussianReal 0 1).map (fun u => m + a * u) =
      gaussianReal m (a ^ 2).toNNReal := by
  calc
    _ = ((gaussianReal 0 1).map (fun u => a * u)).map (fun u => m + u) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = gaussianReal m (a ^ 2).toNNReal := by
      rw [gaussianReal_map_const_mul]
      simp only [mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
      congr 1
      apply NNReal.eq
      exact (Real.coe_toNNReal _ (sq_nonneg a)).symm

/-- Positive-test change of variables. No integrability premise is needed. -/
theorem lintegral_standardGaussian_affine_scale (m a : ℝ) (ha : a ≠ 0)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻u, f (m + a * u) ∂gaussianReal 0 1) =
      ∫⁻x, gaussianPDF m (a ^ 2).toNNReal x * f x := by
  have hav : (a ^ 2).toNNReal ≠ 0 := by positivity
  rw [← lintegral_map hf (by fun_prop), standardGaussian_affine_scale_map,
    gaussianReal_of_var_ne_zero _ hav,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  rfl

/-- Tonelli and the two scalar affine transports produce the actual
triangular density. This includes arbitrary off-diagonal entries. -/
theorem planarStandardGaussian_triangular_lintegral
    (mx my a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻g, f (mx + a * g.1, my + b * g.1 + c * g.2) ∂planarStandardGaussian) =
      ∫⁻y, ENNReal.ofReal (planarTriangularGaussianDensity mx my a b c y) * f y := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun xy =>
    gaussianPDF (my + b * ((xy.1 - mx) / a)) (c ^ 2).toNNReal xy.2 * f xy
  have hF : Measurable F := by
    unfold F gaussianPDF gaussianPDFReal
    fun_prop
  let G : ℝ → ℝ≥0∞ := fun x => ∫⁻y, F (x, y)
  have hG : Measurable G := hF.lintegral_prod_right
  have heq (u : ℝ) : (mx + a * u - mx) / a = u := by
    field_simp
    <;> ring
  calc
    _ = ∫⁻u, ∫⁻v, f (mx + a * u, my + b * u + c * v)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
      exact lintegral_prod _ (hf.comp (by fun_prop)).aemeasurable
    _ = ∫⁻u, G (mx + a * u) ∂gaussianReal 0 1 := by
      apply lintegral_congr
      intro u
      rw [lintegral_standardGaussian_affine_scale (my + b * u) c hc
        (fun y => f (mx + a * u, y)) (hf.comp (by fun_prop))]
      simp only [G, F, heq]
    _ = ∫⁻x, gaussianPDF mx (a ^ 2).toNNReal x * G x :=
      lintegral_standardGaussian_affine_scale mx a ha G hG
    _ = ∫⁻x, ∫⁻y, gaussianPDF mx (a ^ 2).toNNReal x * F (x, y) := by
      apply lintegral_congr
      intro x
      exact (lintegral_const_mul _ (hF.comp (by fun_prop))).symm
    _ = ∫⁻y : ℝ × ℝ, gaussianPDF mx (a ^ 2).toNNReal y.1 * F y := by
      exact (lintegral_prod _ ((measurable_gaussianPDF _ _).comp measurable_fst
        |>.mul hF).aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro y
      simp only [planarTriangularGaussianDensity, F, gaussianPDF,
        ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_assoc]

namespace PlanarGaussianStep

/-- A Borel density formula for a Gaussian step; its identification with
the kernel requires the two diagonal entries to be nonzero. -/
def density (d : PlanarGaussianStep) (z y : ℝ × ℝ) : ℝ :=
  planarTriangularGaussianDensity (d.meanX z) (d.meanY z)
    (d.lowerXX z) (d.lowerYX z) (d.lowerYY z) y

theorem density_joint_measurable (d : PlanarGaussianStep) :
    Measurable (fun zy : (ℝ × ℝ) × (ℝ × ℝ) => d.density zy.1 zy.2) := by
  have hmx : Measurable (fun zy : (ℝ × ℝ) × (ℝ × ℝ) => d.meanX zy.1) :=
    d.meanX_measurable.comp measurable_fst
  have hmy : Measurable (fun zy : (ℝ × ℝ) × (ℝ × ℝ) => d.meanY zy.1) :=
    d.meanY_measurable.comp measurable_fst
  have ha : Measurable (fun zy : (ℝ × ℝ) × (ℝ × ℝ) => d.lowerXX zy.1) :=
    d.lowerXX_measurable.comp measurable_fst
  have hb : Measurable (fun zy : (ℝ × ℝ) × (ℝ × ℝ) => d.lowerYX zy.1) :=
    d.lowerYX_measurable.comp measurable_fst
  have hc : Measurable (fun zy : (ℝ × ℝ) × (ℝ × ℝ) => d.lowerYY zy.1) :=
    d.lowerYY_measurable.comp measurable_fst
  have hx : Measurable (fun zy : (ℝ × ℝ) × (ℝ × ℝ) => zy.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun zy : (ℝ × ℝ) × (ℝ × ℝ) => zy.2.2) := measurable_snd.comp measurable_snd
  exact (measurable_uncurry_gaussianPDFReal.comp
    (hmx.prodMk ((ha.pow_const 2).real_toNNReal.prodMk hx))).mul
      (measurable_uncurry_gaussianPDFReal.comp
        ((hmy.add (hb.mul ((hx.sub hmx).div ha))).prodMk
          ((hc.pow_const 2).real_toNNReal.prodMk hy)))

theorem density_measurable (d : PlanarGaussianStep) (z : ℝ × ℝ) :
    Measurable (d.density z) :=
  d.density_joint_measurable.comp (measurable_const.prodMk measurable_id)

theorem density_nonnegative (d : PlanarGaussianStep) (z y : ℝ × ℝ) :
    0 ≤ d.density z y := planarTriangularGaussianDensity_nonnegative _ _ _ _ _ _

theorem density_pos (d : PlanarGaussianStep) (z : ℝ × ℝ)
    (hXX : d.lowerXX z ≠ 0) (hYY : d.lowerYY z ≠ 0) (y : ℝ × ℝ) :
    0 < d.density z y := planarTriangularGaussianDensity_positive _ _ _ _ _ hXX hYY y

/-- Exact density of the genuine Markov kernel, derived from its Gaussian
innovation construction rather than imposed as an alternative kernel. -/
theorem kernel_eq_withDensity (d : PlanarGaussianStep) (z : ℝ × ℝ)
    (hXX : d.lowerXX z ≠ 0) (hYY : d.lowerYY z ≠ 0) :
    d.kernel z = volume.withDensity (fun y => ENNReal.ofReal (d.density z y)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [d.kernel_apply, lintegral_map hf (d.update_measurable_right z),
    lintegral_withDensity_eq_lintegral_mul _ (d.density_measurable z).ennreal_ofReal hf]
  exact planarStandardGaussian_triangular_lintegral _ _ _ _ _ hXX hYY f hf

/-- Normalization is inherited from the actual transition probability. -/
theorem density_lintegral (d : PlanarGaussianStep) (z : ℝ × ℝ)
    (hXX : d.lowerXX z ≠ 0) (hYY : d.lowerYY z ≠ 0) :
    (∫⁻y, ENNReal.ofReal (d.density z y)) = 1 := by
  have hm := congrArg (fun μ : Measure (ℝ × ℝ) => μ univ)
    (d.kernel_eq_withDensity z hXX hYY)
  simpa only [measure_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using hm.symm

/-- The explicit density is genuinely integrable and has mass one. -/
theorem density_integrable_mass (d : PlanarGaussianStep) (z : ℝ × ℝ)
    (hXX : d.lowerXX z ≠ 0) (hYY : d.lowerYY z ≠ 0) :
    Integrable (d.density z) volume ∧ (∫y, d.density z y) = 1 := by
  have hn : 0 ≤ᵐ[volume] d.density z := ae_of_all _ (d.density_nonnegative z)
  have hm := d.density_lintegral z hXX hYY
  constructor
  · apply (lintegral_ofReal_ne_top_iff_integrable
      (d.density_measurable z).aestronglyMeasurable hn).mp
    rw [hm]
    exact ENNReal.one_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae hn
      (d.density_measurable z).aestronglyMeasurable, hm, ENNReal.toReal_one]

/-- Integration against the actual transition is the explicit weighted
Lebesgue integral. This equality does not assume integrability of the test. -/
theorem kernel_integral_density (d : PlanarGaussianStep) (z : ℝ × ℝ)
    (hXX : d.lowerXX z ≠ 0) (hYY : d.lowerYY z ≠ 0) (f : ℝ × ℝ → ℝ) :
    (∫y, f y ∂d.kernel z) = ∫y, d.density z y * f y := by
  rw [d.kernel_eq_withDensity z hXX hYY,
    integral_withDensity_eq_integral_toReal_smul₀
      (d.density_measurable z).ennreal_ofReal.aemeasurable
      (ae_of_all volume (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    simp only [ENNReal.toReal_ofReal (d.density_nonnegative z y), smul_eq_mul])

end PlanarGaussianStep
end
end LSV
