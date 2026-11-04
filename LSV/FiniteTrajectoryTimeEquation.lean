import LSV.DiscreteTimeIntegrationByParts
import LSV.FiniteTrajectoryWeakTime

open MeasureTheory Set
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- Exact temporal equation of a SOLVED finite trajectory. The generator and
penalty are the actual stored step fields, not an assumed limiting PDE.
The terminal term is retained, so no endpoint condition is hidden. -/
theorem time_equation_on_span (s : g.FiniteFourierTrajectory m κ)
    (φ : ℝ × ℝ → ℝ) (hφ : φ ∈ finiteEntropySpan (g.generators m))
    (β β' : ℝ → ℝ) (hβ' : Continuous β')
    (hderiv : ∀ t, HasDerivAt β (β' t) t) :
    (∫ t, β' t * finiteCellStep g.tau
      (fun i => densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ) t) +
    (∑ i : Fin N, g.tau * β ((i.val:ℝ)*g.tau) *
      rectIntegral g.initial.Lx g.initial.Ly
        (fun x y => φ (x,y) * (s.D i.succ).operator (x,y))) +
    β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ -
    β ((N:ℝ)*g.tau) *
      densityTestPairing g.initial.Lx g.initial.Ly (s.D (Fin.last N)).p φ =
    ∑ i : Fin N, g.tau * κ * β ((i.val:ℝ)*g.tau) *
      h4Pairing g.initial.Lx g.initial.Ly φ
        (finiteEntropyPotential (g.basisFunctions m) (s.c i)) := by
  have ht := (finiteCellStep_time_integration_by_parts g.tau g.positive_tau.le
    (fun k => densityTestPairing g.initial.Lx g.initial.Ly (s.D k).p φ)
    β β' hβ' hderiv).2
  simp only [s.initial_eq] at ht
  simp_rw [s.moment_increment_on_span _ φ hφ] at ht
  have hs : (∑ i : Fin N, β ((i.val:ℝ)*g.tau) *
      (g.tau * rectIntegral g.initial.Lx g.initial.Ly
        (fun x y => φ (x,y) * (s.D i.succ).operator (x,y)) -
      g.tau * κ * h4Pairing g.initial.Lx g.initial.Ly φ
        (finiteEntropyPotential (g.basisFunctions m) (s.c i)))) =
      (∑ i : Fin N, g.tau * β ((i.val:ℝ)*g.tau) *
        rectIntegral g.initial.Lx g.initial.Ly
          (fun x y => φ (x,y) * (s.D i.succ).operator (x,y))) -
      ∑ i : Fin N, g.tau * κ * β ((i.val:ℝ)*g.tau) *
        h4Pairing g.initial.Lx g.initial.Ly φ
          (finiteEntropyPotential (g.basisFunctions m) (s.c i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs] at ht
  linarith

end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
