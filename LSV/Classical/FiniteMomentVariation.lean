import LSV.FiniteMomentVariation
import LSV.Classical.UniformGridOperator

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Uniform BV control for finite-test moments, with a derived test
seminorm and an explicit actual penalty-energy budget. The latter is a
conclusion of finite_fourier_grid_uniform_energy for the constructed family. -/
theorem finite_moment_variation_uniform (g : ClassicalPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ φ, ContDiff ℝ ∞ φ → PeriodicXY φ g.initial.Lx g.initial.Ly →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ N (hN : 0 < N) m κ,
        0 ≤ κ → κ ≤ 1 → ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
          φ ∈ finiteEntropySpan ((g.toScalarGrid N hN).generators m) → ∀ R,
          (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
            (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
          s.momentVariation φ ≤ g.T*(M*Q)+g.T*h4Energy g.initial.Lx g.initial.Ly φ*|R|+1 := by
  obtain ⟨Q,hQ,hgen⟩ := g.trajectory_operator_uniform_bound hg
  refine ⟨Q,hQ,?_⟩
  intro φ hφ hpφ
  obtain ⟨M,hM,hTest⟩ := g.initial.exists_test_derivative_bound φ hφ
  refine ⟨M,hM,?_⟩
  intro N hN m κ hκ hκ1 s hspan R hpen
  have hb := s.moment_variation_bound hκ φ hspan (M*Q) (hgen N hN m κ s φ M hφ hpφ hM hTest)
  have hp := s.penalty_variation_squared hκ g.T |R| (g.total_grid_time N hN) φ hφ
    (hpen.trans (le_abs_self R))
  change (s.penaltyVariation φ)^2 ≤ κ*g.T*h4Energy g.initial.Lx g.initial.Ly φ*|R| at hp
  have hτ : (g.toScalarGrid N hN).tau=g.tau N := rfl
  rw [hτ,g.total_grid_time N hN] at hb
  have hT := g.positive_T
  have hE := h4Energy_nonnegative g.initial.Lx g.initial.Ly φ
  have hcost := mul_le_mul_of_nonneg_right hκ1
    (mul_nonneg (mul_nonneg hT.le hE) (abs_nonneg R))
  have hps : s.penaltyVariation φ ≤ g.T*h4Energy g.initial.Lx g.initial.Ly φ*|R|+1 := by
    have hs : (s.penaltyVariation φ)^2 ≤ g.T*h4Energy g.initial.Lx g.initial.Ly φ*|R| := by nlinarith
    nlinarith [sq_nonneg (s.penaltyVariation φ-1)]
  nlinarith
end ClassicalPeriodicScalarCurve
end
end LSV
