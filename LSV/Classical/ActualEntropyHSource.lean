import LSV.ActualEntropyHSource
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualConditionalEntropyLimit

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

def timeEntropyH (g : ClassicalPeriodicScalarCurve) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (g.timeK w)^2+(g.timeDriftRem (w.1,w.2.2))^2

theorem timeEntropyH_continuous (g : ClassicalPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    Continuous g.timeEntropyH :=
  ((g.smooth_timeK hg).continuous.pow 2).add
    (((g.smooth_timeDriftRem hg).continuous.comp (continuous_fst.prodMk continuous_snd.snd)).pow 2)

/-- The actual finite H-source field is the sampled primitive weight times
that SAME finite density. The averaged price coefficient does not enter H. -/
theorem trajectory_entropyH_sampling_identity (g : ClassicalPeriodicScalarCurve)
    (N : ℕ) (hN : 0<N) (m : ℕ) (κ : ℝ)
    (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ) (t : ℝ) (z : ℝ × ℝ) :
    finiteCellStep (g.tau N) (fun i : Fin N =>
      (((s.D i.succ).k z)^2+((s.D i.succ).driftRem z.2)^2)*(s.D i.succ).p z) t=
      s.gridSampledProduct g.timeEntropyH t z := by
  unfold PeriodicScalarGrid.FiniteFourierTrajectory.gridSampledProduct
  congr 1
  funext i
  have ht : ((i.val:ℝ)+1)*(g.toScalarGrid N hN).tau=g.time N i.succ := by
    simp only [time,Fin.val_succ,Nat.cast_add,Nat.cast_one]; rfl
  rw [ht,s.candidate_eq i]
  rfl
end ClassicalPeriodicScalarCurve

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The untested H-source converges strongly L1 for the actual selected
subsequence and its actual density limit. No source convergence is assumed. -/
theorem actual_entropyH_density_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (fun w => g.timeEntropyH w*L.density w)
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
      Tendsto (fun n => ∫ w : ℝ × (ℝ × ℝ),
        |finiteCellStep (g.tau (L.index n+1))
          (fun i : Fin (L.index n+1) =>
            ((((S.trajectory (L.index n)).D i.succ).k w.2)^2+
              (((S.trajectory (L.index n)).D i.succ).driftRem w.2.2)^2)*
              ((S.trajectory (L.index n)).D i.succ).p w.2) w.1-
          g.timeEntropyH w*L.density w|
        ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly))) atTop (𝓝 0) := by
  have hh := S.sampled_products_L1_tendsto g.timeEntropyH (g.timeEntropyH_continuous hg)
    L.index L.strict_index.tendsto_atTop L.density (L1.integrable_coeFn L.density)
    L.support (S.density_limit_L1_integral _ _ L.strong)
  simpa only [← g.trajectory_entropyH_sampling_identity] using hh
end ClassicalSelectedFiniteDensitySequence

end
end LSV
