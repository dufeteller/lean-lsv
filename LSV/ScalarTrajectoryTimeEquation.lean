import LSV.ActualWeakFourierLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- Scalar increments are derived from the exact scalar marginal step.
They carry NO entropy-variable penalty, since these modes are absent from
that finite span. -/
theorem moment_increment_scalar (s : g.FiniteFourierTrajectory m κ) (i : Fin N)
    (χ : ℝ → ℝ) (hχ : Continuous χ) :
    densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p (fun z => χ z.1) -
      densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p (fun z => χ z.1) =
    g.tau*rectIntegral g.initial.Lx g.initial.Ly
      (fun x y => χ x*(s.D i.succ).operator (x,y)) := by
  have hscalar (x : ℝ) :
      ((s.D i.succ).q x-marginal (s.D i.succ).Ly (s.D i.castSucc).p x)/g.tau =
        scalarForward (s.D i.succ).a (s.D i.succ).q x := by
    have ha : (s.D i.succ).a = (g.coeff i).a := by rw [s.candidate_eq i]; rfl
    have hold : marginal (s.D i.succ).Ly (s.D i.castSucc).p = g.q i.castSucc := by
      rw [(s.profile i.succ).2.1, ← (s.profile i.castSucc).2.1]
      exact (s.profile i.castSucc).2.2
    rw [hold,(s.profile i.succ).2.2,ha]
    exact g.scalar_step i x
  have hz := (s.D i.succ).stepResidual_annihilates_scalar (s.D i.castSucc).p
    (s.D i.castSucc).sp.continuous g.tau hscalar χ
  have hx := (s.D i.succ).stepResidual_moment_pairing (s.D i.castSucc).p
    (fun z => χ z.1) g.tau (s.D i.castSucc).sp.continuous (hχ.comp continuous_fst)
  rw [(s.profile i.succ).1,(s.profile i.succ).2.1] at hz hx
  rw [hx] at hz
  have he := congrArg (fun r : ℝ => g.tau*r) hz
  have hn : g.tau ≠ 0 := ne_of_gt g.positive_tau
  field_simp [hn] at he
  nlinarith

/-- Exact scalar temporal equation including both endpoints, obtained from
the same implicit density interpolant and the independent scalar step. -/
theorem time_equation_scalar (s : g.FiniteFourierTrajectory m κ)
    (χ : ℝ → ℝ) (hχ : Continuous χ)
    (β β' : ℝ → ℝ) (hβ' : Continuous β')
    (hderiv : ∀ t, HasDerivAt β (β' t) t) :
    (∫ t, β' t * finiteCellStep g.tau
      (fun i => densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p (fun z => χ z.1)) t) +
    (∑ i : Fin N, g.tau * β ((i.val:ℝ)*g.tau) *
      rectIntegral g.initial.Lx g.initial.Ly (fun x y => χ x*(s.D i.succ).operator (x,y))) +
    β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p (fun z => χ z.1) -
    β ((N:ℝ)*g.tau) * densityTestPairing g.initial.Lx g.initial.Ly
      (s.D (Fin.last N)).p (fun z => χ z.1) = 0 := by
  have ht := (finiteCellStep_time_integration_by_parts g.tau g.positive_tau.le
    (fun k => densityTestPairing g.initial.Lx g.initial.Ly (s.D k).p (fun z => χ z.1))
    β β' hβ' hderiv).2
  simp only [s.initial_eq] at ht
  simp_rw [s.moment_increment_scalar _ χ hχ] at ht
  have hs : (∑ i : Fin N, β ((i.val:ℝ)*g.tau) *
      (g.tau * rectIntegral g.initial.Lx g.initial.Ly
        (fun x y => χ x*(s.D i.succ).operator (x,y)))) =
      ∑ i : Fin N, g.tau * β ((i.val:ℝ)*g.tau) *
        rectIntegral g.initial.Lx g.initial.Ly
          (fun x y => χ x*(s.D i.succ).operator (x,y)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs] at ht
  linarith
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
