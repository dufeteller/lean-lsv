import LSV.MixedFluxModelIdentity
import LSV.Classical.ActualMixedFluxLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

def limitConditionalMoment (g : ClassicalPeriodicScalarCurve) (p : ℝ × (ℝ × ℝ) → ℝ) : ℝ × ℝ → ℝ :=
  Calibration.conditionalMoment (ν := volume.restrict (Icc 0 g.initial.Ly))
    (g.limitAssociatedDensity p) g.limitAssociatedVariance g.q
end ClassicalPeriodicScalarCurve
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Positivity of the actual limiting conditional denominator is derived
from the prescribed marginal and the already identified variance product. -/
theorem limit_conditional_moment_positive (hg : g.SmoothFactorTimeProfile)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p))
    (hp0 : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w)
    (hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), w.1 ∉ Ioc 0 g.T → p w=0) :
    ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx, 0 < g.limitConditionalMoment p tx := by
  have hP0 := active_cylinder_ae g.T g.initial.Lx g.initial.Ly _ hp0
  have hV : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      g.limitAssociatedDensity p w ≠ 0 → 0 < g.limitAssociatedVariance w :=
    ae_of_all _ (fun w _ => (g.coeff w.1.1).pV (w.1.2,w.2))
  have hN := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _
    (S.actual_variance_density_L1_tendsto hg f hf p hlim hsupp).1
  exact Calibration.conditional_moment_positive (g.limitAssociatedDensity p) g.limitAssociatedVariance g.q
    hP0 hV hN (S.active_prescribed_marginal f hf p hlim) g.active_q_positive

/-- The root-product limit equals the model's rho eta sqrt(a V/M) p,
including the zero-density set. No positive lower bound for p or M is used. -/
theorem limit_mixed_flux_model_identity (hg : g.SmoothFactorTimeProfile)
    (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p))
    (hp0 : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w)
    (hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), w.1 ∉ Ioc 0 g.T → p w=0) :
    ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      g.limitMixedFlux p w=(g.coeff w.1.1).rho (w.1.2,w.2)*(g.coeff w.1.1).eta w.2*
        Real.sqrt (g.a w.1*(g.limitAssociatedVariance w/g.limitConditionalMoment p w.1))*
          g.limitAssociatedDensity p w := by
  have hP0 := active_cylinder_ae g.T g.initial.Lx g.initial.Ly _ hp0
  have hM : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      0 < g.limitConditionalMoment p w.1 := Measure.quasiMeasurePreserving_fst.ae
        (S.limit_conditional_moment_positive hg f hf p hlim hp0 hsupp)
  filter_upwards [hP0,hM] with w hP hM
  have hP' : 0 ≤ g.limitAssociatedDensity p w := hP
  have hr : 0 < g.limitAssociatedVariance w/g.limitConditionalMoment p w.1 :=
    div_pos ((g.coeff w.1.1).pV (w.1.2,w.2)) hM
  have he : g.limitCalibratedFlux p w=(g.limitAssociatedVariance w/g.limitConditionalMoment p w.1)*g.limitAssociatedDensity p w := by
    unfold ClassicalPeriodicScalarCurve.limitCalibratedFlux ClassicalPeriodicScalarCurve.limitConditionalMoment Calibration.flux
    ring
  unfold ClassicalPeriodicScalarCurve.limitMixedFlux ClassicalPeriodicScalarCurve.limitMixedCore
  rw [he,Real.sqrt_mul hr.le,mul_assoc,Real.mul_self_sqrt hP',Real.sqrt_mul (g.positive_a w.1.1 w.1.2).le]
  unfold ClassicalPeriodicScalarCurve.timeCorrelationEta ClassicalPeriodicScalarCurve.timeRho ClassicalPeriodicScalarCurve.timeEta
  ring
end ClassicalSelectedFiniteDensitySequence
end
end LSV
