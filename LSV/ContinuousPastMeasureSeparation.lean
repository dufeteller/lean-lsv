import LSV.ScalarMomentErrorBounds
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Bounded continuous tests of an observation determine all its measurable
past events, even for an integrable signed weight. -/
theorem setIntegral_preimage_zero_of_continuous_tests {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [PseudoMetricSpace S] [BorelSpace S]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : Measurable X) (hi : Integrable X μ)
    (g : Ω → S) (hg : Measurable g)
    (ht : ∀ f : S →ᵇ ℝ,(∫ z,f (g z)*X z ∂μ)=0)
    (A : Set S) (hA : MeasurableSet A) : (∫ z in g ⁻¹' A,X z ∂μ)=0 := by
  have hmax (x : ℝ) : max x 0-max (-x) 0=x := by
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx,max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx,max_eq_left (by linarith)]; ring
  let μp := μ.withDensity (fun z=>ENNReal.ofReal (X z))
  let μm := μ.withDensity (fun z=>ENNReal.ofReal (-X z))
  letI : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  letI : IsFiniteMeasure μm := isFiniteMeasure_withDensity_ofReal hi.neg.hasFiniteIntegral
  have hpint (f : S →ᵇ ℝ) : (∫ w,f w ∂μp.map g)=(∫ z,f (g z)*max (X z) 0 ∂μ) := by
    rw [integral_map_of_stronglyMeasurable hg f.continuous.stronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul (hX.ennreal_ofReal)
      (ae_of_all _ (fun z=>ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal',smul_eq_mul,mul_comm]
  have hmint (f : S →ᵇ ℝ) : (∫ w,f w ∂μm.map g)=(∫ z,f (g z)*max (-X z) 0 ∂μ) := by
    rw [integral_map_of_stronglyMeasurable hg f.continuous.stronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul (show Measurable (fun z=>ENNReal.ofReal (-X z)) from hX.neg.ennreal_ofReal)
      (ae_of_all _ (fun z=>ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal',smul_eq_mul,mul_comm]
  have hmaps : μp.map g=μm.map g := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [hpint,hmint]
    have hip := integrable_bounded_mul μ (fun z=>f (g z)) _ (f.continuous.measurable.comp hg)
      hi.pos_part ‖f‖ (fun z=>f.norm_coe_le_norm _)
    have him := integrable_bounded_mul μ (fun z=>f (g z)) _ (f.continuous.measurable.comp hg)
      hi.neg_part ‖f‖ (fun z=>f.norm_coe_le_norm _)
    apply sub_eq_zero.mp
    rw [← integral_sub hip him]
    convert ht f using 1
    congr 1; funext z
    rw [← mul_sub,hmax]
  have hmeas := congrArg (fun ν : Measure S=>ν A) hmaps
  rw [Measure.map_apply hg hA,Measure.map_apply hg hA] at hmeas
  change μ.withDensity (fun z=>ENNReal.ofReal (X z)) (g ⁻¹' A)=
    μ.withDensity (fun z=>ENNReal.ofReal (-X z)) (g ⁻¹' A) at hmeas
  rw [withDensity_apply _ (hg hA),withDensity_apply _ (hg hA)] at hmeas
  have hpos : ENNReal.ofReal (∫ z in g ⁻¹' A,max (X z) 0 ∂μ)=
      ∫⁻ z in g ⁻¹' A,ENNReal.ofReal (X z) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hi.pos_part.integrableOn
      (ae_of_all _ (fun z=>le_max_right _ _))]
    simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    apply lintegral_congr
    intro z
    exact max_eq_left bot_le
  have hneg : ENNReal.ofReal (∫ z in g ⁻¹' A,max (-X z) 0 ∂μ)=
      ∫⁻ z in g ⁻¹' A,ENNReal.ofReal (-X z) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hi.neg_part.integrableOn
      (ae_of_all _ (fun z=>le_max_right _ _))]
    simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    apply lintegral_congr
    intro z
    exact max_eq_left bot_le
  rw [← hpos,← hneg] at hmeas
  have heq := congrArg ENNReal.toReal hmeas
  have hp0 : 0≤∫ z in g ⁻¹' A,max (X z) 0 ∂μ := integral_nonneg (fun z=>le_max_right _ _)
  have hm0 : 0≤∫ z in g ⁻¹' A,max (-X z) 0 ∂μ := integral_nonneg (fun z=>le_max_right _ _)
  rw [ENNReal.toReal_ofReal hp0,ENNReal.toReal_ofReal hm0] at heq
  have he : (fun z=>X z)=(fun z=>max (X z) 0-max (-X z) 0) := by
    funext z; exact (hmax (X z)).symm
  rw [he,integral_sub hi.pos_part.integrableOn hi.neg_part.integrableOn,heq,sub_self]

end
end LSV
