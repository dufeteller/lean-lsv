import LSV.ActualTorusFactorCoefficients
import LSV.Classical.ActualTorusVariance

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Integrable actual associated fluxes yield weighted coefficient bounds
on precisely the same rectangular occupation base. -/
theorem weighted_coefficient_integrable_of_actual_flux (L : S.StrongDensityLimit)
    (C : ℝ × (ℝ × ℝ) → ℝ) (F : (ℝ × ℝ) × ℝ → ℝ)
    (hi : Integrable F (activeJointMeasure g.T g.initial.Lx g.initial.Ly))
    (heq : F =ᵐ[activeJointMeasure g.T g.initial.Lx g.initial.Ly]
      (fun w => C (w.1.1,(w.1.2,w.2))*L.density (w.1.1,(w.1.2,w.2)))) :
    Integrable (fun w => L.density w*C w) S.occupationBase := by
  have hm := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have hh : Integrable (fun w => C w*L.density w)
      ((activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) :=
    (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp (hi.congr heq)
  have ht : activeTimeMeasure g.T=compactTimeMeasure g.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
  rw [ht] at hh
  simpa only [occupationBase,mul_comm] using hh

def rectangularMixedCovariance (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.timeRho w*g.timeEta (w.1,w.2.2)*Real.sqrt (S.rectangularEffectiveVariance L w)

theorem rectangularMixedCovariance_measurable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Measurable (S.rectangularMixedCovariance L) := by
  have hc : Measurable (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.2)) := measurable_fst.prodMk measurable_snd.snd
  exact (hg.rho.continuous.measurable.mul (hg.eta.continuous.measurable.comp hc)).mul
    (S.rectangularEffectiveVariance_measurable hg L).sqrt

theorem actual_mixed_flux_completed_covariance (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    g.limitMixedFlux L.density =ᵐ[activeJointMeasure g.T g.initial.Lx g.initial.Ly]
      (fun w => S.rectangularMixedCovariance L (w.1.1,(w.1.2,w.2))*L.density (w.1.1,(w.1.2,w.2))) := by
  have hi := S.limit_mixed_flux_model_identity hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  have hm : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      S.positiveConditionalMoment L w.1=g.limitConditionalMoment L.density w.1 :=
    Measure.quasiMeasurePreserving_fst.ae (S.positiveConditionalMoment_eq_ae hg L)
  filter_upwards [hi,hm] with w hw hM
  have hroot : g.a w.1*(g.limitAssociatedVariance w/g.limitConditionalMoment L.density w.1)=
      S.rectangularEffectiveVariance L (w.1.1,(w.1.2,w.2)) := by
    change g.a w.1*(g.limitAssociatedVariance w/g.limitConditionalMoment L.density w.1)=
      g.a w.1*g.limitAssociatedVariance w/S.positiveConditionalMoment L w.1
    rw [hM]
    ring
  rw [hroot] at hw
  exact hw

theorem rectangularMixedCovariance_weighted_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (fun w => L.density w*S.rectangularMixedCovariance L w) S.occupationBase :=
  S.weighted_coefficient_integrable_of_actual_flux L _ _
    (S.associated_mixed_flux_L1_tendsto hg L.index L.strict_index L.density L.strong L.nonnegative L.support).1
    (S.actual_mixed_flux_completed_covariance hg L)

theorem timeFactorDiffusion_measurable (hg : g.SmoothFactorTimeProfile) : Measurable g.timeFactorDiffusion := by
  exact (hg.eta.continuous.measurable.comp (measurable_fst.prodMk measurable_snd.snd)).pow_const 2

theorem timeFactorDrift_measurable (hg : g.SmoothFactorTimeProfile) : Measurable g.timeFactorDrift :=
  hg.drift.continuous.measurable.comp (measurable_fst.prodMk measurable_snd.snd)

theorem timeFactorDiffusion_weighted_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (fun w => L.density w*g.timeFactorDiffusion w) S.occupationBase :=
  S.weighted_coefficient_integrable_of_actual_flux L _ _
    (S.remaining_generator_flux_L1_limits hg L).2.1.1 (ae_of_all _ (fun _ => rfl))

theorem timeFactorDrift_weighted_integrable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (fun w => L.density w*g.timeFactorDrift w) S.occupationBase :=
  S.weighted_coefficient_integrable_of_actual_flux L _ _
    (S.remaining_generator_flux_L1_limits hg L).2.2.1 (ae_of_all _ (fun _ => rfl))
end ClassicalSelectedFiniteDensitySequence
end
end LSV
