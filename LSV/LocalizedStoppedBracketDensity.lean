import LSV.LocalizedVariableBracketFiniteCompensator
import LSV.LocalizedContinuousMartingaleStopping

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The actual Lebesgue density of a compensator stopped at a finite stopping
time. The single endpoint has no effect on the Lebesgue integral. -/
def stoppedBracketDensity (d : OriginalLSVCoefficientValues) {Ω : Type*}
    (θ : ℝ → Ω → ℝ) (τ : Ω → Icc (0:ℝ) d.T) (s : ℝ) (ω : Ω) : ℝ :=
  (Iic (τ ω).1).indicator (fun u => θ u ω) s

theorem finite_stoppingTime_measurable
    (d : OriginalLSVCoefficientValues) {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (τ : Ω → Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T)))) :
    Measurable τ := by
  apply measurable_of_Iic
  intro t
  have hh := ℱ.le t _ (hτ t)
  simpa only [preimage, mem_Iic, WithTop.coe_le_coe] using hh

theorem stoppedBracketDensity_measurable
    (d : OriginalLSVCoefficientValues) {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ → Ω → ℝ) (hθ : Measurable (fun w:ℝ×Ω => θ w.1 w.2))
    (τ : Ω → Icc (0:ℝ) d.T) (hτ : Measurable τ) :
    Measurable (fun w:ℝ×Ω => d.stoppedBracketDensity θ τ w.1 w.2) := by
  classical
  exact hθ.ite (measurableSet_le measurable_fst
    ((measurable_subtype_coe.comp hτ).comp measurable_snd)) measurable_const

theorem stoppedBracketDensity_primitive
    (d : OriginalLSVCoefficientValues) {Ω : Type*}
    (θ : ℝ → Ω → ℝ) (τ : Ω → Icc (0:ℝ) d.T)
    (t : Icc (0:ℝ) d.T) (ω : Ω) :
    d.bracketDensityPrimitive (d.stoppedBracketDensity θ τ) t ω =
      d.bracketDensityPrimitive θ (min t (τ ω)) ω := by
  unfold bracketDensityPrimitive stoppedBracketDensity
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
  rfl

/-- Bounding the stopped compensator constructs finite expected bracket
energy from pathwise integrability, even if the unstopped bracket has
infinite expectation. -/
theorem stoppedBracketDensity_integrable_of_energy_bound
    (d : OriginalLSVCoefficientValues) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : ℝ → Ω → ℝ) (hθm : Measurable (fun w:ℝ×Ω => θ w.1 w.2))
    (hθn : ∀ᵐ w ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ w.2 w.1)
    (hpath : ∀ᵐ ω ∂μ, IntegrableOn (θ · ω) (Ioc 0 d.T))
    (τ : Ω → Icc (0:ℝ) d.T) (hτ : Measurable τ)
    (R : ℝ) (hb : ∀ᵐ ω ∂μ, d.bracketDensityPrimitive θ (τ ω) ω ≤ R) :
    Integrable (fun w:Ω×ℝ => d.stoppedBracketDensity θ τ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) := by
  let V := d.stoppedBracketDensity θ τ
  have hVm : Measurable (fun w:Ω×ℝ => V w.2 w.1) :=
    (d.stoppedBracketDensity_measurable θ hθm τ hτ).comp measurable_swap
  apply (integrable_prod_iff hVm.aestronglyMeasurable).mpr
  have hVi : ∀ᵐ ω ∂μ, IntegrableOn (V · ω) (Ioc 0 d.T) := by
    filter_upwards [hpath] with ω hω
    exact hω.indicator measurableSet_Iic
  refine ⟨hVi, ?_⟩
  apply (integrable_const R).mono'
    hVm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [hb, Measure.ae_ae_of_ae_prod hθn] with ω hω hnω
  have hnorm : (∫ s in Ioc 0 d.T, ‖V s ω‖) = d.bracketDensityPrimitive θ (τ ω) ω := by
    have hp : ∀ᵐ s ∂volume.restrict (Ioc 0 d.T), ‖V s ω‖ = V s ω := by
      filter_upwards [hnω] with s hs
      apply Real.norm_of_nonneg
      classical
      change 0 ≤ (Iic (τ ω).1).indicator (fun u => θ u ω) s
      by_cases hm : s ∈ Iic (τ ω).1
      · simpa only [indicator_of_mem hm] using hs
      · simp only [indicator_of_notMem hm, le_refl]
    rw [integral_congr_ae hp]
    change (∫ s in Ioc 0 d.T, (Iic (τ ω).1).indicator (fun u => θ u ω) s) = _
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
      min_eq_right (τ ω).2.2]
    rfl
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), hnorm]
  exact hω

end OriginalLSVCoefficientValues
end
end LSV
