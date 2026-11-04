import LSV.RealTimeTorusLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter
open scoped Topology CompactlySupported
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A nonnegative mass-one density defines the ORIGINAL Lebesgue-weighted
probability measure, without any normalized Haar-volume factor. -/
theorem withDensity_probability {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → ℝ) (hi : Integrable p μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hm : (∫ x, p x ∂μ)=1) :
    IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (p x))) := by
  apply isProbabilityMeasure_iff.mpr
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hp,hm,ENNReal.ofReal_one]

/-- Integration against that density is the usual weighted integral. -/
theorem integral_withDensity_ofReal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → ℝ) (hp : AEMeasurable p μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ p x) (f : X → ℝ) :
    (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (p x)))=(∫ x, p x*f x ∂μ) := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp.ennreal_ofReal
    (ae_of_all μ (fun x => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hpos] with x hx
  simp only [ENNReal.toReal_ofReal hx,smul_eq_mul]
end
end LSV
