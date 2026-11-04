import LSV.ActiveCylinderLimits
import LSV.Classical.ActualPrescribedMarginalLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem active_prescribed_marginal (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p)) :
    (fun tx : ℝ × ℝ => ∫ y in Icc 0 g.initial.Ly, p (tx.1,(tx.2,y))) =ᵐ[activePriceMeasure g.T g.initial.Lx] g.q := by
  have hle : activePriceMeasure g.T g.initial.Lx ≤
      (volume : Measure ℝ).prod (volume.restrict (Icc 0 g.initial.Lx)) :=
    Measure.prod_mono Measure.restrict_le_self (le_refl _)
  have hh := (S.actual_limit_prescribed_marginal f hf p hlim).filter_mono (ae_mono hle)
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx, tx.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hh,ht] with tx hx ht
  simpa only [ClassicalPeriodicScalarCurve.windowMarginal,timeWindow,Set.indicator_of_mem ht,one_mul] using hx
end ClassicalSelectedFiniteDensitySequence

/-- q is positive only on the actual time cylinder used in calibration;
no artificial claim of positivity of its zero extension is made. -/
theorem ClassicalPeriodicScalarCurve.active_q_positive (g : ClassicalPeriodicScalarCurve) :
    ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx, 0 < g.q tx := by
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx, tx.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  exact ht.mono (fun tx ht => g.positive_q tx.1 ⟨ht.1.le,ht.2⟩ tx.2)
end
end LSV
