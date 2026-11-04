import LSV.ScalarResolventPotential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarResolventKernel_integrable : Integrable scalarResolventKernel := by
  have hl : IntegrableOn scalarResolventKernel (Iic 0) := by
    apply ((integrableOn_exp_Iic 0).div_const 2).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp only [scalarResolventKernel, abs_of_nonpos (show x ≤ (0:ℝ) from hx), neg_neg]
  have hr : IntegrableOn scalarResolventKernel (Ioi 0) := by
    apply ((integrableOn_exp_neg_Ioi 0).div_const 2).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [scalarResolventKernel, abs_of_pos (show (0:ℝ) < x from hx)]
  have hh := integrableOn_union.mpr ⟨hl,hr⟩
  simpa only [Iic_union_Ioi, integrableOn_univ] using hh

theorem scalarResolventKernel_mass : (∫ x, scalarResolventKernel x) = 1 := by
  have hl : (∫ x in Iic 0, scalarResolventKernel x) = 1/2 := by
    calc
      _ = ∫ x in Iic 0, Real.exp x / 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
        simp only [scalarResolventKernel, abs_of_nonpos (show x ≤ (0:ℝ) from hx), neg_neg]
      _ = 1/2 := by rw [integral_div, integral_exp_Iic_zero]
  have hr : (∫ x in Ioi 0, scalarResolventKernel x) = 1/2 := by
    calc
      _ = ∫ x in Ioi 0, Real.exp (-x) / 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        simp only [scalarResolventKernel, abs_of_pos (show (0:ℝ) < x from hx)]
      _ = 1/2 := by rw [integral_div, integral_exp_neg_Ioi_zero]
  rw [← integral_add_compl measurableSet_Iic scalarResolventKernel_integrable,
    compl_Iic, hl, hr]
  norm_num

/-- Resolvent smoothing of any probability has mass one on R. Fubini uses
the L1 kernel, so no moment or density of the input measure is needed. -/
theorem scalarResolventPotential_integrable_mass (μ : ProbabilityMeasure ℝ) :
    Integrable (scalarResolventPotential μ) ∧ (∫ x, scalarResolventPotential μ x) = 1 := by
  let F := fun z : ℝ × ℝ => scalarResolventKernel (z.2-z.1)
  have hFm : StronglyMeasurable F :=
    (scalarResolventKernel_continuous.comp (continuous_snd.sub continuous_fst)).stronglyMeasurable
  have hs (y : ℝ) : Integrable (fun x => scalarResolventKernel (x-y)) :=
    scalarResolventKernel_integrable.comp_sub_right y
  have hm (y : ℝ) : (∫ x, scalarResolventKernel (x-y)) = 1 := by
    rw [integral_sub_right_eq_self, scalarResolventKernel_mass]
  have hFi : Integrable F ((μ : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hs, ?_⟩
    have he : (fun y => ∫ x, ‖F (y,x)‖) = fun _ => (1:ℝ) := by
      funext y
      simp only [F, Real.norm_eq_abs, abs_of_nonneg (scalarResolventKernel_bounds _).1]
      exact hm y
    rw [he]
    exact integrable_const _
  refine ⟨hFi.integral_prod_right, ?_⟩
  calc
    (∫ x, scalarResolventPotential μ x) =
        ∫ y, (∫ x, scalarResolventKernel (x-y)) ∂(μ : Measure ℝ) :=
      (integral_integral_swap hFi).symm
    _ = 1 := by simp_rw [hm]; simp

/-- The resolvent belongs to L2 even when the input law is a point mass.
This initial energy space is consequently available without strengthening
the theorem's initial-data assumptions. -/
theorem scalarResolventPotential_memLp_two (μ : ProbabilityMeasure ℝ) :
    MemLp (scalarResolventPotential μ) 2 volume := by
  have hi := (scalarResolventPotential_integrable_mass μ).1
  have hc := scalarResolventPotential_continuous μ
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  apply (hi.const_mul (1/2)).mono' (hc.pow 2).aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    change ‖scalarResolventPotential μ x ^ 2‖ ≤ (1/2) * scalarResolventPotential μ x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    obtain ⟨h0,h1⟩ := scalarResolventPotential_bounds μ x
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)])

end
end LSV
