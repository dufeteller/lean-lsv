import LSV.GeneratorFluxIntegrability
import LSV.Classical.FiniteGeneratorFluxIdentification

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

theorem sampled_multiplier_integrable (g : ClassicalPeriodicScalarCurve)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) (n : ℕ) (u : (ℝ × ℝ) × ℝ → ℝ)
    (hu : Integrable u (activeJointMeasure g.T g.initial.Lx g.initial.Ly)) :
    Integrable (fun w => g.associatedSampledField n F w*u w) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
  obtain ⟨C,_,hbound,_⟩ := g.associatedSampledField_bounds_tendsto F hF
  exact hu.bdd_mul (g.associatedSampledField_measurable n F hF).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs,Function.comp_apply] using hbound n)

theorem price_multiplier_integrable (g : ClassicalPeriodicScalarCurve) (n : ℕ) (u : (ℝ × ℝ) × ℝ → ℝ)
    (hu : Integrable u (activeJointMeasure g.T g.initial.Lx g.initial.Ly)) :
    Integrable (fun w => g.associatedAveragedPrice n w*u w) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
  obtain ⟨C,_,hbound,_⟩ := g.associatedAveragedPrice_bounds_tendsto
  exact hu.bdd_mul (g.associatedAveragedPrice_measurable n).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs,Function.comp_apply] using hbound n)
end ClassicalPeriodicScalarCurve
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- All reconstructed finite generator fluxes are genuinely integrable;
this is not inferred from a real-valued integral of a nonintegrable function. -/
theorem remaining_generator_flux_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.associatedPriceFlux n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Integrable (S.associatedFactorDiffusionFlux n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Integrable (S.associatedFactorDriftFlux n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
  have hF := S.associated_flux_integrable_nonnegative hg n
  have hP := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _ (S.density_integrable n)
  have hDiff : Continuous g.timeFactorDiffusion := (hg.eta.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).pow 2
  have hDrift : Continuous g.timeFactorDrift := hg.drift.continuous.comp (continuous_fst.prodMk continuous_snd.snd)
  exact ⟨g.price_multiplier_integrable n _ hF.1,g.sampled_multiplier_integrable g.timeFactorDiffusion hDiff n _ hP,
    g.sampled_multiplier_integrable g.timeFactorDrift hDrift n _ hP⟩

/-- Integrability of the complete mixed flux also holds for every actual
finite member, including grids before any asymptotic cutoff. -/
theorem associated_mixed_flux_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.associatedMixedFlux n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
  have hP := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _ (S.density_integrable n)
  have hP0 : ∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly, 0 ≤ S.associatedDensity n w :=
    ae_of_all _ (fun w => S.density_nonnegative n (w.1.1,(w.1.2,w.2)))
  have hF := S.associated_flux_integrable_nonnegative hg n
  have hcore : Integrable (S.associatedMixedCore n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) :=
    (sqrt_memLp_two _ hF.1 hF.2).integrable_mul (sqrt_memLp_two _ hP hP0)
  obtain ⟨C,_,hbound,_⟩ := g.associatedPriceRoot_bounds_tendsto
  have hp := hcore.bdd_mul
    (Real.continuous_sqrt.measurable.comp (g.associatedAveragedPrice_measurable n)).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs,Function.comp_apply] using hbound n)
  have hCorr : Continuous g.timeCorrelationEta := hg.rho.continuous.mul
    (hg.eta.continuous.comp (continuous_fst.prodMk continuous_snd.snd))
  exact g.sampled_multiplier_integrable g.timeCorrelationEta hCorr n _ hp
end ClassicalSelectedFiniteDensitySequence
end
end LSV
