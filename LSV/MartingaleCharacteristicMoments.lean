import LSV.MartingaleQuadraticIncrement
import LSV.ScalarMomentErrorBounds
import Mathlib.Analysis.Complex.Trigonometric

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Deterministic quadratic compensators give the exact second moment
of each increment, without assuming Gaussianity. -/
theorem martingale_unit_bracket_increment_second_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (u : ι → ℝ) (hQ : Martingale (fun t ω => (M t ω)^2-u t) ℱ μ)
    (hM2 : ∀ t,MemLp (M t) 2 μ) (s t : ι) (hst : s≤t) :
    (∫ ω,(M t ω-M s ω)^2 ∂μ)=u t-u s := by
  have hz := martingale_quadratic_increment_condExp_zero μ ℱ M (fun t _ => u t)
    hM hQ hM2 s t hst
  have he := integral_congr_ae hz
  rw [integral_condExp (ℱ.le s),integral_zero] at he
  have hi : Integrable (fun ω => (M t ω-M s ω)^2) μ := ((hM2 t).sub (hM2 s)).integrable_sq
  rw [integral_sub hi (integrable_const (u t-u s))] at he
  simpa using sub_eq_zero.mp he

/-- The third absolute moment is controlled by the second and fourth moments. -/
theorem integral_abs_cube_le_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : MemLp X 2 μ)
    (h4 : Integrable (fun ω => (X ω)^4) μ)
    (A B : ℝ) (h2b : (∫ ω,(X ω)^2 ∂μ)≤A) (h4b : (∫ ω,(X ω)^4 ∂μ)≤B) :
    Integrable (fun ω => |X ω|^3) μ ∧
      (∫ ω,|X ω|^3 ∂μ)≤Real.sqrt A*Real.sqrt B := by
  have hsq : MemLp (fun ω => (X ω)^2) 2 μ :=
    (memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.pow 2)).mpr
      (by simpa only [Pi.pow_apply,← pow_mul] using h4)
  have he (ω) : |X ω|^3=|X ω| * |(X ω)^2| := by rw [abs_pow]; ring
  have hi : Integrable (fun ω => |X ω| * |(X ω)^2|) μ := by
    simpa only [Pi.mul_apply,abs_mul] using (hX.integrable_mul hsq).abs
  refine ⟨by simpa only [he] using hi,?_⟩
  simp_rw [he]
  have hb := integral_abs_mul_le_sqrt μ X (fun ω => (X ω)^2) hX hsq
  simp only [← pow_mul] at hb
  exact hb.trans (mul_le_mul (Real.sqrt_le_sqrt h2b) (Real.sqrt_le_sqrt h4b)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- An integrable real variable times a bounded complex observation is
integrable. This is used for observations measurable in the past. -/
theorem integrable_complex_bounded_real_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℂ) (X : Ω → ℝ)
    (hH : AEStronglyMeasurable H μ) (hX : Integrable X μ)
    (C : ℝ) (hb : ∀ ω, ‖H ω‖≤C) :
    Integrable (fun ω => (X ω:ℂ)*H ω) μ := by
  apply (hX.norm.mul_const C).mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hX.aestronglyMeasurable).mul hH)
  exact ae_of_all _ (fun ω => by
    change ‖(X ω:ℂ)*H ω‖≤‖X ω‖*C
    simp only [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg _))

/-- A past-measurable complex observation preserves a zero conditional mean. -/
theorem integral_complex_observation_zero_of_condExp {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤m0)
    (H : Ω → ℂ) (X : Ω → ℝ) (hH : StronglyMeasurable[m] H) (hX : Integrable X μ)
    (C : ℝ) (hb : ∀ ω, ‖H ω‖≤C)
    (hz : condExp m μ X=ᵐ[μ] (fun _ => 0)) :
    (∫ ω,(X ω:ℂ)*H ω ∂μ)=0 := by
  letI : MeasurableSpace Ω := m0
  have hi := integrable_complex_bounded_real_mul μ H X (hH.mono hm).aestronglyMeasurable hX C hb
  have hi' : Integrable (X • H) μ := hi
  have he := condExp_smul_of_aestronglyMeasurable_right hX hi' hH.aestronglyMeasurable
  rw [← integral_condExp hm]
  calc
    _ = ∫ ω,(0:ℂ) ∂μ := integral_congr_ae (by
      filter_upwards [he,hz] with ω he hz
      change condExp m μ (fun ω => (X ω:ℂ)*H ω) ω= ((condExp m μ X ω : ℝ) : ℂ)*H ω at he
      rw [he,hz]
      simp)
    _ = 0 := integral_zero _ _

end
end LSV
