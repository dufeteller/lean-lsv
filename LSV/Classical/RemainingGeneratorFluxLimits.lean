import LSV.RemainingGeneratorFluxLimits
import LSV.Classical.ConstructedStrongDensityLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

def timeFactorDiffusion (g : ClassicalPeriodicScalarCurve) (w : ℝ × (ℝ × ℝ)) : ℝ := (g.timeEta (w.1,w.2.2))^2
def timeFactorDrift (g : ClassicalPeriodicScalarCurve) (w : ℝ × (ℝ × ℝ)) : ℝ := g.timeDrift (w.1,w.2.2)
def limitPriceFlux (g : ClassicalPeriodicScalarCurve) (p : ℝ × (ℝ × ℝ) → ℝ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.a w.1*g.limitCalibratedFlux p w
def limitFactorDiffusionFlux (g : ClassicalPeriodicScalarCurve) (p : ℝ × (ℝ × ℝ) → ℝ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.timeFactorDiffusion (w.1.1,(w.1.2,w.2))*g.limitAssociatedDensity p w
def limitFactorDriftFlux (g : ClassicalPeriodicScalarCurve) (p : ℝ × (ℝ × ℝ) → ℝ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.timeFactorDrift (w.1.1,(w.1.2,w.2))*g.limitAssociatedDensity p w

theorem price_multiplier_L1_tendsto (g : ClassicalPeriodicScalarCurve)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (un : ℕ → (ℝ × ℝ) × ℝ → ℝ) (u : (ℝ × ℝ) × ℝ → ℝ)
    (hun : ∀ n, Integrable (un n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly))
    (hu : Integrable u (activeJointMeasure g.T g.initial.Lx g.initial.Ly))
    (hL1 : Tendsto (fun n => ∫ w, |un n w-u w| ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) :
    Integrable (fun w => g.a w.1*u w) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Tendsto (fun n => ∫ w, |g.associatedAveragedPrice (f n) w*un n w-g.a w.1*u w|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound,ht⟩ := g.associatedAveragedPrice_bounds_tendsto
  exact bounded_multiplier_L1 un (fun n => g.associatedAveragedPrice (f n)) u (fun w => g.a w.1) C hun hu
    (fun n => (g.associatedAveragedPrice_measurable (f n)).aestronglyMeasurable)
    (g.smooth_a.continuous.comp continuous_fst).aestronglyMeasurable hC
    (fun n => hbound (f n)) (ht.mono (fun w hw => hw.comp hf)) hL1
end ClassicalPeriodicScalarCurve
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def associatedPriceFlux (n : ℕ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.associatedAveragedPrice n w*S.associatedCalibratedFlux n w
def associatedFactorDiffusionFlux (n : ℕ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.associatedSampledField n g.timeFactorDiffusion w*S.associatedDensity n w
def associatedFactorDriftFlux (n : ℕ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  g.associatedSampledField n g.timeFactorDrift w*S.associatedDensity n w

theorem remaining_generator_flux_L1_limits (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    (Integrable (g.limitPriceFlux L.density) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
      Tendsto (fun n => ∫ w, |S.associatedPriceFlux (L.index n) w-g.limitPriceFlux L.density w|
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) ∧
    (Integrable (g.limitFactorDiffusionFlux L.density) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
      Tendsto (fun n => ∫ w, |S.associatedFactorDiffusionFlux (L.index n) w-g.limitFactorDiffusionFlux L.density w|
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) ∧
    (Integrable (g.limitFactorDriftFlux L.density) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
      Tendsto (fun n => ∫ w, |S.associatedFactorDriftFlux (L.index n) w-g.limitFactorDriftFlux L.density w|
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) := by
  have hF := S.limit_flux_integrable_nonnegative hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  have hFn := fun n => (S.associated_flux_integrable_nonnegative hg (L.index n)).1
  have hPrice := g.price_multiplier_L1_tendsto L.index L.strict_index.tendsto_atTop _ _ hFn hF.1
    (S.actual_calibrated_flux_L1_tendsto hg L.index L.strict_index L.density L.strong L.nonnegative L.support)
  have hP := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly L.density (L1.integrable_coeFn L.density)
  have hPn := fun n => active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _ (S.density_integrable (L.index n))
  have hPL1 := active_cylinder_L1_tendsto g.T g.initial.Lx g.initial.Ly (fun n => S.density (L.index n)) L.density
    (fun n => S.density_integrable (L.index n)) (L1.integrable_coeFn L.density) (S.density_limit_L1_integral L.index L.density L.strong)
  have hDiff : Continuous g.timeFactorDiffusion := (hg.eta.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).pow 2
  have hDrift : Continuous g.timeFactorDrift := hg.drift.continuous.comp (continuous_fst.prodMk continuous_snd.snd)
  exact ⟨hPrice,g.sampled_multiplier_L1_tendsto g.timeFactorDiffusion hDiff L.index L.strict_index.tendsto_atTop
    (fun n => S.associatedDensity (L.index n)) (g.limitAssociatedDensity L.density) hPn hP hPL1,
    g.sampled_multiplier_L1_tendsto g.timeFactorDrift hDrift L.index L.strict_index.tendsto_atTop
      (fun n => S.associatedDensity (L.index n)) (g.limitAssociatedDensity L.density) hPn hP hPL1⟩
end ClassicalSelectedFiniteDensitySequence
end
end LSV
