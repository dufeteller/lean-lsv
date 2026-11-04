import LSV.ActualPrescribedMarginalLimit
import LSV.CalibratedFluxConvergence

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

def activeTimeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)
def activePriceMeasure (T Lx : ℝ) : Measure (ℝ × ℝ) :=
  (activeTimeMeasure T).prod (volume.restrict (Icc 0 Lx))
def activeJointMeasure (T Lx Ly : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  (activePriceMeasure T Lx).prod (volume.restrict (Icc 0 Ly))

instance activeTimeMeasure_finite (T : ℝ) : IsFiniteMeasure (activeTimeMeasure T) := by
  unfold activeTimeMeasure; infer_instance
instance activePriceMeasure_finite (T Lx : ℝ) : IsFiniteMeasure (activePriceMeasure T Lx) := by
  unfold activePriceMeasure; infer_instance
instance activeJointMeasure_finite (T Lx Ly : ℝ) : IsFiniteMeasure (activeJointMeasure T Lx Ly) := by
  unfold activeJointMeasure; infer_instance

/-- Restriction to the active time window and reassociation are genuine
measure operations; no positivity of the zero temporal tails is required. -/
theorem active_cylinder_integrable (T Lx Ly : ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (hp : Integrable p ((volume : Measure ℝ).prod (rectangleMeasure Lx Ly))) :
    Integrable (fun w : (ℝ × ℝ) × ℝ => p (w.1.1,(w.1.2,w.2))) (activeJointMeasure T Lx Ly) := by
  have hle : (activeTimeMeasure T).prod (rectangleMeasure Lx Ly) ≤ (volume : Measure ℝ).prod (rectangleMeasure Lx Ly) :=
    Measure.prod_mono Measure.restrict_le_self (le_refl _)
  have hi := hp.mono_measure hle
  exact (measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))).integrable_comp_of_integrable hi

theorem active_cylinder_L1_tendsto (T Lx Ly : ℝ)
    (pn : ℕ → ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (hpn : ∀ n, Integrable (pn n) ((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)))
    (hp : Integrable p ((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)))
    (hL1 : Tendsto (fun n => ∫ w, |pn n w-p w|
      ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly))) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ, |pn n (w.1.1,(w.1.2,w.2))-p (w.1.1,(w.1.2,w.2))|
      ∂activeJointMeasure T Lx Ly) atTop (𝓝 0) := by
  have hm := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx)) (volume.restrict (Icc 0 Ly))
  have hb (n : ℕ) : (∫ w : (ℝ × ℝ) × ℝ, |pn n (w.1.1,(w.1.2,w.2))-p (w.1.1,(w.1.2,w.2))|
      ∂activeJointMeasure T Lx Ly) ≤
      (∫ w, |pn n w-p w| ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly))) := by
    have he := hm.integral_comp' (fun w => |pn n w-p w|)
    change (∫ w : (ℝ × ℝ) × ℝ, |pn n (w.1.1,(w.1.2,w.2))-p (w.1.1,(w.1.2,w.2))| ∂activeJointMeasure T Lx Ly) = _ at he
    rw [he]
    exact integral_mono_measure (Measure.prod_mono Measure.restrict_le_self (le_refl (rectangleMeasure Lx Ly)))
      (ae_of_all _ (fun _ => abs_nonneg _)) ((hpn n).sub hp).abs
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) hb hL1

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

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
  simpa only [SmoothPeriodicScalarCurve.windowMarginal,timeWindow,Set.indicator_of_mem ht,one_mul] using hx
end SelectedFiniteDensitySequence

/-- q is positive only on the actual time cylinder used in calibration;
no artificial claim of positivity of its zero extension is made. -/
theorem SmoothPeriodicScalarCurve.active_q_positive (g : SmoothPeriodicScalarCurve) :
    ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx, 0 < g.q tx := by
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx, tx.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  exact ht.mono (fun tx ht => g.positive_q tx.1 ⟨ht.1.le,ht.2⟩ tx.2)
end
end LSV
