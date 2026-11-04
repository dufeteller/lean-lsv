import LSV.NarrowContinuousKernel
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A single jointly measurable nonnegative density represents every
absolutely continuous slice of a narrowly continuous probability curve.
No absolute continuity at the initial time is required. A fixed Gaussian
reference makes the kernel Radon--Nikodym theorem applicable to finite
kernels; equivalence with Lebesgue measure is proved, not assumed. -/
theorem narrowContinuousCurve_measurable_density {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : X → ProbabilityMeasure ℝ) (hμ : Continuous μ) :
    ∃ p : X × ℝ → ℝ, Measurable p ∧ (∀ z, 0 ≤ p z) ∧
      ∀ t : X, (μ t : Measure ℝ) ≪ volume →
        volume.withDensity (fun x => ENNReal.ofReal (p (t,x))) = (μ t : Measure ℝ) := by
  let κ := narrowContinuousKernel μ hμ
  let η := Kernel.const X (gaussianReal 0 1)
  let F : X × ℝ → ℝ≥0∞ := fun z => gaussianPDF 0 1 z.2 * κ.rnDeriv η z.1 z.2
  have hm : Measurable F :=
    ((measurable_gaussianPDF 0 1).comp measurable_snd).mul (κ.measurable_rnDeriv η)
  refine ⟨fun z => (F z).toReal, hm.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_⟩
  intro t hac
  have hgauss : volume ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have hR : ∀ᵐ x ∂volume, κ.rnDeriv η t x ≠ ⊤ :=
    hgauss.ae_le (κ.rnDeriv_ne_top η (a := t))
  have hF : ∀ᵐ x ∂volume, F (t,x) ≠ ⊤ := by
    filter_upwards [hR] with x hx
    exact ENNReal.mul_ne_top gaussianPDF_ne_top hx
  calc
    volume.withDensity (fun x => ENNReal.ofReal (F (t,x)).toReal) =
        volume.withDensity (fun x => F (t,x)) := by
      apply withDensity_congr_ae
      exact hF.mono (fun _ hx => ENNReal.ofReal_toReal hx)
    _ = (gaussianReal 0 1).withDensity (κ.rnDeriv η t) := by
      change volume.withDensity (gaussianPDF 0 1 * κ.rnDeriv η t) = _
      rw [withDensity_mul volume (measurable_gaussianPDF 0 1) (κ.measurable_rnDeriv_right η t),
        ← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    _ = (μ t : Measure ℝ) := by
      have he := Kernel.withDensity_rnDeriv_eq (κ := κ) (η := η) (a := t) (hac.trans hgauss)
      rw [Kernel.withDensity_apply _ (κ.measurable_rnDeriv η)] at he
      exact he

end
end LSV
