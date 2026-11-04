import LSV.ActualEntropyTimeIdentification
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.SelectedEntropyDistribution

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- The time-cell entropy field is the actual conditional entropy of the
same finite density and its exact sampled marginal, also on temporal tails. -/
theorem gridConditionalEntropyDensity_formula (g : ClassicalPeriodicScalarCurve)
    (N : ℕ) (hN : 0<N) (m : ℕ) (κ : ℝ)
    (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ) (w : ℝ × (ℝ × ℝ)) :
    s.gridConditionalEntropyDensity w=s.gridDensity w.1 w.2*
      Real.log (s.gridDensity w.1 w.2/g.sampledMarginal N (w.1,w.2.1)) := by
  by_cases ht : w.1∈Ioc 0 ((N:ℝ)*g.tau N)
  · obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau N) w.1 ht
    have hq := g.trajectory_factor_marginal N hN m κ s (w.1,w.2.1)
    rw [s.gridDensity_on_cell i w.1 hi] at hq
    have hdq : (∫ y in Icc 0 g.initial.Ly, (s.D i.succ).p (w.2.1,y))=(s.D i.succ).q w.2.1 := by
      have hLy : (s.D i.succ).Ly=g.initial.Ly := (s.profile i.succ).2.1
      rw [← hLy]; rfl
    have hqs : g.sampledMarginal N (w.1,w.2.1)=(s.D i.succ).q w.2.1 := hq.symm.trans hdq
    rw [hqs,s.gridDensity_on_cell i w.1 hi]
    unfold PeriodicScalarGrid.FiniteFourierTrajectory.gridConditionalEntropyDensity
    change finiteCellStep (g.tau N) (fun i => (s.D i.succ).p w.2*(s.D i.succ).zeta w.2) w.1=_
    rw [finiteCellStep_on_cell _ (g.tau_positive N hN) _ i _ hi]
    rfl
  · rw [s.gridDensity_outside w.1 ht]
    unfold PeriodicScalarGrid.FiniteFourierTrajectory.gridConditionalEntropyDensity
    change finiteCellStep (g.tau N) (fun i => (s.D i.succ).p w.2*(s.D i.succ).zeta w.2) w.1=_
    rw [finiteCellStep_outside _ (g.tau_positive N hN).le _ _ ht]
    simp
end ClassicalPeriodicScalarCurve

end
end LSV
