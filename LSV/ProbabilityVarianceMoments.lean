import LSV.ActualScalarEnvelopeIntegrability
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Lower moment integrability is a CONSEQUENCE of a primitive moment of
order beta >= 1. No second moment is requested. -/
theorem probability_integrable_of_power (v : Ω → ℝ) (β : ℝ) (hβ : 1 ≤ β)
    (hv : AEStronglyMeasurable v μ) (hp : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hi : Integrable (fun x => (v x)^β) μ) : Integrable v μ := by
  apply ((integrable_const (1:ℝ)).add hi).mono' hv
  filter_upwards [hp] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg hx]
  change v x ≤ 1+(v x)^β
  by_cases h : v x ≤ 1
  · linarith [Real.rpow_nonneg hx β]
  · have hh := Real.self_le_rpow_of_one_le (le_of_not_ge h) hβ
    linarith

theorem probability_positive_mean (v : Ω → ℝ) (hv : Integrable v μ)
    (hp : ∀ᵐ x ∂μ, 0 < v x) : 0 < ∫ x, v x ∂μ := by
  have hn := hp.mono (fun _ h => h.le)
  have hnon : 0 ≤ ∫ x, v x ∂μ := integral_nonneg_of_ae hn
  by_contra h
  have hz : (∫ x, v x ∂μ)=0 := le_antisymm (le_of_not_gt h) hnon
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hv).mp hz
  obtain ⟨x,hx,hpx⟩ := (he.and hp).exists
  rw [hx] at hpx
  exact (lt_irrefl (0:ℝ)) hpx

/-- Harmonic Jensen from a pointwise square. There is no lower bound on v,
and convexity of inverse at zero is never invoked. -/
theorem probability_inverse_mean_le (v : Ω → ℝ) (hv : Integrable v μ)
    (hp : ∀ᵐ x ∂μ, 0 < v x) (hinv : Integrable (fun x => (v x)⁻¹) μ) :
    (∫ x, v x ∂μ)⁻¹ ≤ ∫ x, (v x)⁻¹ ∂μ := by
  let M := ∫ x, v x ∂μ
  have hM : 0 < M := probability_positive_mean v hv hp
  have hi : Integrable (fun x => 2/M-v x/M^2) μ := (integrable_const (2/M)).sub (hv.div_const (M^2))
  have hb : ∀ᵐ x ∂μ, 2/M-v x/M^2 ≤ (v x)⁻¹ := by
    filter_upwards [hp] with x hx
    have hs : 0 ≤ (v x-M)^2/(M^2*v x) := div_nonneg (sq_nonneg _) (by positivity)
    have he : (v x-M)^2/(M^2*v x)=(v x)⁻¹-2/M+v x/M^2 := by
      field_simp [ne_of_gt hM,ne_of_gt hx]
      ring
    rw [he] at hs
    linarith
  have hh := integral_mono_ae hi hinv hb
  have he : (∫ x, 2/M-v x/M^2 ∂μ)=M⁻¹ := by
    rw [integral_sub (integrable_const (2/M)) (hv.div_const (M^2)),integral_const,integral_div]
    simp only [probReal_univ,one_smul]
    change 2/M-M/M^2=M⁻¹
    field_simp [ne_of_gt hM]
    ring
  rwa [he] at hh

theorem probability_mean_power_le (v : Ω → ℝ) (β : ℝ) (hβ : 1 ≤ β)
    (hp : ∀ᵐ x ∂μ, 0 ≤ v x) (hv : Integrable v μ)
    (hi : Integrable (fun x => (v x)^β) μ) :
    (∫ x, v x ∂μ)^β ≤ ∫ x, (v x)^β ∂μ := by
  exact (convexOn_rpow hβ).map_integral_le (Real.continuous_rpow_const (by linarith)).continuousOn
    isClosed_Ici hp hv hi

/-- The inverse conditional-moment estimate uses only the SAME primitive
inverse moment of order beta, including beta arbitrarily close to one. -/
theorem probability_inverse_mean_power_le (v : Ω → ℝ) (β : ℝ) (hβ : 1 ≤ β)
    (hp : ∀ᵐ x ∂μ, 0 < v x) (hv : Integrable v μ)
    (hi : Integrable (fun x => ((v x)⁻¹)^β) μ) :
    ((∫ x, v x ∂μ)⁻¹)^β ≤ ∫ x, ((v x)⁻¹)^β ∂μ := by
  have hinv := probability_integrable_of_power (fun x => (v x)⁻¹) β hβ
    hv.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable (hp.mono (fun _ h => inv_nonneg.mpr h.le)) hi
  have hle := probability_inverse_mean_le v hv hp hinv
  have h0 : 0 ≤ (∫ x, v x ∂μ)⁻¹ := inv_nonneg.mpr (probability_positive_mean v hv hp).le
  exact (Real.rpow_le_rpow h0 hle (by linarith)).trans
    (probability_mean_power_le (fun x => (v x)⁻¹) β hβ
      (hp.mono (fun _ h => inv_nonneg.mpr h.le)) hinv hi)
end
end LSV
