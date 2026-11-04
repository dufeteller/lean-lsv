import LSV.UniformGridOperator

open MeasureTheory Set
open scoped ContDiff BigOperators
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

def momentVariation (s : g.FiniteFourierTrajectory m κ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i : Fin N, |densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ-
    densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p φ|

def penaltyVariation (s : g.FiniteFourierTrajectory m κ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i : Fin N, g.tau*κ*|h4Pairing g.initial.Lx g.initial.Ly φ
    (finiteEntropyPotential (g.basisFunctions m) (s.c i))|

/-- Total moment variation from the actual finite weak increment identity. -/
theorem moment_variation_bound (s : g.FiniteFourierTrajectory m κ) (hκ : 0 ≤ κ)
    (φ : ℝ × ℝ → ℝ) (hφ : φ ∈ finiteEntropySpan (g.generators m)) (C : ℝ)
    (hgen : ∀ i : Fin N, |rectIntegral g.initial.Lx g.initial.Ly
      (fun x y => φ (x,y)*(s.D i.succ).operator (x,y))| ≤ C) :
    s.momentVariation φ ≤ (N:ℝ)*g.tau*C+s.penaltyVariation φ := by
  have hp (i : Fin N) :
      |densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ-
        densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p φ| ≤
      g.tau*C+g.tau*κ*|h4Pairing g.initial.Lx g.initial.Ly φ
        (finiteEntropyPotential (g.basisFunctions m) (s.c i))| := by
    rw [s.moment_increment_on_span i φ hφ]
    have hh := abs_sub_le
      (g.tau*rectIntegral g.initial.Lx g.initial.Ly (fun x y => φ (x,y)*(s.D i.succ).operator (x,y))) 0
      (g.tau*κ*h4Pairing g.initial.Lx g.initial.Ly φ (finiteEntropyPotential (g.basisFunctions m) (s.c i)))
    simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg g.positive_tau.le,abs_of_nonneg hκ] at hh
    have hm := mul_le_mul_of_nonneg_left (hgen i) g.positive_tau.le
    nlinarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  change s.momentVariation φ ≤ (N:ℝ)*(g.tau*C)+s.penaltyVariation φ at hh
  nlinarith

theorem penalty_variation_squared (s : g.FiniteFourierTrajectory m κ) (hκ : 0 ≤ κ)
    (T R : ℝ) (hTime : (N:ℝ)*g.tau=T) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (henergy : (∑ i : Fin N, g.tau*κ*h4Energy g.initial.Lx g.initial.Ly
      (finiteEntropyPotential (g.basisFunctions m) (s.c i))) ≤ R) :
    (s.penaltyVariation φ)^2 ≤ κ*T*h4Energy g.initial.Lx g.initial.Ly φ*R := by
  exact h4_penalty_sum_bound _ _ g.tau κ T R g.positive_tau.le hκ hTime φ hφ
    (fun i => finiteEntropyPotential (g.basisFunctions m) (s.c i))
    (fun i => finiteEntropyPotential_smooth _ (fun j => (g.basis_profile m j).1) _) henergy
end PeriodicScalarGrid.FiniteFourierTrajectory

namespace SmoothPeriodicScalarCurve

/-- Uniform BV control for finite-test moments, with a derived test
seminorm and an explicit actual penalty-energy budget. The latter is a
conclusion of finite_fourier_grid_uniform_energy for the constructed family. -/
theorem finite_moment_variation_uniform (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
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
end SmoothPeriodicScalarCurve
end
end LSV
