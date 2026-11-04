import LSV.LocalizedVariableBracketStepEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The actual energy measure associated with an absolutely continuous random
quadratic compensator. It is finite when the bracket density is integrable;
no boundedness or positive lower bound is required. -/
def bracketEnergyMeasure (d : OriginalLSVCoefficientValues)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (θ : ℝ→Ω→ℝ) : Measure (Ω×ℝ) :=
  (μ.prod (volume.restrict (Ioc 0 d.T))).withDensity (fun w=>ENNReal.ofReal (θ w.2 w.1))

theorem bracketEnergyMeasure_finite (d : OriginalLSVCoefficientValues)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (θ : ℝ→Ω→ℝ)
    (hi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T)))) :
    IsFiniteMeasure (d.bracketEnergyMeasure μ θ) :=
  isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral

/-- Equality with the genuine iterated weighted energy for bounded measurable
fields. This identifies the measure used in the Hilbert completion. -/
theorem bracketEnergyMeasure_square_integral (d : OriginalLSVCoefficientValues)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (θ : ℝ→Ω→ℝ) (hm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (F : ℝ→Ω→ℝ) (hF : Measurable (fun w:ℝ×Ω=>F w.1 w.2))
    (C : ℝ) (hC : ∀s ω,|F s ω|≤C) :
    (∫w,(F w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ)=
      ∫ω,(∫s in Ioc 0 d.T,(F s ω)^2*θ s ω) ∂μ := by
  have hFi : Integrable (fun w:Ω×ℝ=>(F w.2 w.1)^2*θ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) := by
    apply hi.bdd_mul ((hF.comp measurable_swap).pow_const 2).aestronglyMeasurable
    exact ae_of_all _ (fun w=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      change (F w.2 w.1)^2≤C^2
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hC w.2 w.1) 2)
  unfold bracketEnergyMeasure
  have hme : Measurable (fun w:Ω×ℝ=>ENNReal.ofReal (θ w.2 w.1)) :=
    (hm.comp measurable_swap).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hme
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  calc
    _=∫w,(F w.2 w.1)^2*θ w.2 w.1 ∂μ.prod (volume.restrict (Ioc 0 d.T)) := by
      apply integral_congr_ae
      filter_upwards [hn] with w hw
      simp only [ENNReal.toReal_ofReal hw,smul_eq_mul,mul_comm]
    _= _:=integral_prod _ hFi

end OriginalLSVCoefficientValues
end
end LSV
