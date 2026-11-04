import LSV.ActualMomentTimeApproximation
import LSV.Classical.SelectedDensityL1

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Fixed coarse centers approximate the actual moments of every finite
density trajectory. The coefficient error is its genuine moment variation,
not a supplied temporal approximation property. -/
theorem actual_moment_coarse_time_approximation (g : ClassicalPeriodicScalarCurve)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∃ centers : Fin M → ℝ, ∀ N (hN : 0 < N) m κ
      (s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ) (φ : ℝ × ℝ → ℝ),
      ∃ assign : Fin N → Fin M,
      Integrable (fun t => s.momentInterpolant φ t-
        finiteJumpPath (densityTestPairing g.initial.Lx g.initial.Ly (s.D 0).p φ)
          (fun i => centers (assign i))
          (fun i => densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ-
            densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p φ) t) volume ∧
      (∫ t, |s.momentInterpolant φ t-
        finiteJumpPath (densityTestPairing g.initial.Lx g.initial.Ly (s.D 0).p φ)
          (fun i => centers (assign i))
          (fun i => densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ-
            densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p φ) t|) ≤
        δ*s.momentVariation φ := by
  obtain ⟨M,centers,ha⟩ := finiteJumpPath_uniform_coarse_approximation g.T δ hδ
  refine ⟨M,centers,?_⟩
  intro N hN m κ s φ
  let times := fun i : Fin N => (i.val:ℝ)*g.tau N
  let jumps := fun i : Fin N => densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ-
    densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p φ
  have ht (i : Fin N) : times i ∈ Icc 0 g.T := by
    have hi : (i.val:ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr (Nat.le_of_lt i.isLt)
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) (g.tau_positive N hN).le
    · have hh := mul_le_mul_of_nonneg_right hi (g.tau_positive N hN).le
      rw [g.total_grid_time N hN] at hh
      exact hh
  obtain ⟨assign,hassign⟩ := ha N times jumps ht
    (densityTestPairing g.initial.Lx g.initial.Ly (s.D 0).p φ)
  exact ⟨assign,hassign⟩
end ClassicalPeriodicScalarCurve
end
end LSV
