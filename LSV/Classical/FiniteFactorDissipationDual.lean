import LSV.Classical.ActualEntropyUniformBudget
import LSV.FiniteFactorDissipationDual
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualDensitySpatialWeakDerivatives

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- An integrated dissipation bound is DERIVED from the actual entropy steps
and source budgets. It is not a new hypothesis on the limiting solution. -/
theorem actual_dissipation_sum_budget (hg : g.SmoothFactorTimeProfile) :
    ∃ B : ℝ, 0≤B ∧ ∀ n,
      (∑ j : Fin (n+1), g.tau (n+1)*((S.trajectory n).D j.succ).dissipation)≤B := by
  obtain ⟨C,hC,hb⟩ := S.actual_entropy_total_budget hg
  let c := (1-g.rhoStar)/8
  have hc : 0<c := div_pos (sub_pos.mpr g.rhoStar_lt_one) (by norm_num)
  refine ⟨C/c,div_nonneg hC hc.le,?_⟩
  intro n
  have hh := hb n
  have hs : 0≤∑ j : Fin (n+1), g.tau (n+1)*|((S.trajectory n).D j.succ).entropySource g.rhoStar| :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (g.tau_positive _ (Nat.succ_pos n)).le (abs_nonneg _))
  simp_rw [abs_of_nonneg ((S.trajectory n).D _).dissipation_nonnegative] at hh
  apply (le_div_iff₀ hc).mpr
  change _+c*_≤C at hh
  linarith
end ClassicalSelectedFiniteDensitySequence
end
end LSV
