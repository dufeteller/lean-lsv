import LSV.FiniteCellSpatialField

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

def gridConditionalEntropyDensity (s : g.FiniteFourierTrajectory m κ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  finiteCellStep g.tau (fun i => (s.D i.succ).p w.2*(s.D i.succ).zeta w.2) w.1

theorem gridConditionalEntropyDensity_integrable (s : g.FiniteFourierTrajectory m κ) :
    Integrable s.gridConditionalEntropyDensity
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) :=
  finiteCell_spatial_field_integrable _ _ _ _
    (fun i => (s.D i.succ).sp.continuous.mul (s.D i.succ).smooth_zeta.continuous)

theorem gridEntropy_spatial_identification (s : g.FiniteFourierTrajectory m κ) (t : ℝ) :
    (∫ z, s.gridConditionalEntropyDensity (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly)=s.gridEntropy t := by
  unfold gridConditionalEntropyDensity gridEntropy finiteCellStep
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases ht : t∈gridTimeCell g.tau i
    · simp only [Set.indicator_of_mem ht]
      have he := rectIntegral_eq_product_integral g.initial.Lx g.initial.Ly
        (fun z => (s.D i.succ).p z*(s.D i.succ).zeta z)
        ((s.D i.succ).sp.continuous.mul (s.D i.succ).smooth_zeta.continuous)
      change (∫ z, (s.D i.succ).p z*(s.D i.succ).zeta z
        ∂((volume.restrict (Icc 0 g.initial.Lx)).prod (volume.restrict (Icc 0 g.initial.Ly))))=_
      rw [← he]
      change _=(s.D i.succ).conditionalEntropy
      rw [← (s.profile i.succ).1,← (s.profile i.succ).2.1]
      rfl
    · simp only [Set.indicator_of_notMem ht,integral_zero]
  · intro i _
    by_cases ht : t∈gridTimeCell g.tau i
    · simp only [Set.indicator_of_mem ht]
      exact continuous_rect_integrable g.initial.Lx g.initial.Ly
        (fun x y => (s.D i.succ).p (x,y)*(s.D i.succ).zeta (x,y))
        ((s.D i.succ).sp.continuous.mul (s.D i.succ).smooth_zeta.continuous)
    · simp only [Set.indicator_of_notMem ht]
      simp
end PeriodicScalarGrid.FiniteFourierTrajectory
namespace SmoothPeriodicScalarCurve

/-- The time-cell entropy field is the actual conditional entropy of the
same finite density and its exact sampled marginal, also on temporal tails. -/
theorem gridConditionalEntropyDensity_formula (g : SmoothPeriodicScalarCurve)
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
end SmoothPeriodicScalarCurve
end
end LSV
