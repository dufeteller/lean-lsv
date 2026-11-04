import LSV.GridSwitchCounting

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

theorem momentInterpolant_initial (s : g.FiniteFourierTrajectory m κ) (φ : ℝ × ℝ → ℝ) :
    s.momentInterpolant φ 0=densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ := by
  have hn (i : Fin N) : ¬ (i.val:ℝ)*g.tau < 0 :=
    not_lt.mpr (mul_nonneg (Nat.cast_nonneg _) g.positive_tau.le)
  simp [momentInterpolant,finiteJumpPath,rightHeaviside,hn,s.initial_eq]

/-- Pointwise, rather than integrated, time control of moments of the actual
solved trajectory. The only error is its actual summed H4 penalty. -/
theorem momentInterpolant_pointwise_modulus_on_span (s : g.FiniteFourierTrajectory m κ)
    (hκ : 0 ≤ κ) (φ : ℝ × ℝ → ℝ) (hφ : φ ∈ finiteEntropySpan (g.generators m))
    (C : ℝ) (hC : 0 ≤ C)
    (hgen : ∀ i : Fin N, |rectIntegral g.initial.Lx g.initial.Ly
      (fun x y => φ (x,y)*(s.D i.succ).operator (x,y))| ≤ C)
    (u v : ℝ) (huv : u ≤ v) :
    |s.momentInterpolant φ v-s.momentInterpolant φ u| ≤
      C*(v-u+g.tau)+s.penaltyVariation φ := by
  let J := fun i : Fin N => densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p φ-
    densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p φ
  let R := fun i : Fin N => g.tau*κ*h4Pairing g.initial.Lx g.initial.Ly φ
    (finiteEntropyPotential (g.basisFunctions m) (s.c i))
  have hj (i : Fin N) : |J i| ≤ g.tau*C+|R i| := by
    dsimp [J,R]
    rw [s.moment_increment_on_span i φ hφ]
    have hh := abs_sub_le
      (g.tau*rectIntegral g.initial.Lx g.initial.Ly (fun x y => φ (x,y)*(s.D i.succ).operator (x,y))) 0
      (g.tau*κ*h4Pairing g.initial.Lx g.initial.Ly φ
        (finiteEntropyPotential (g.basisFunctions m) (s.c i)))
    simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos g.positive_tau,abs_of_nonneg hκ] at hh ⊢
    have hm := mul_le_mul_of_nonneg_left (hgen i) g.positive_tau.le
    linarith
  have hh := finiteJumpPath_pointwise_modulus
    (densityTestPairing g.initial.Lx g.initial.Ly (s.D 0).p φ) g.tau C g.positive_tau.le hC J R hj u v huv
  change |s.momentInterpolant φ v-s.momentInterpolant φ u| ≤ C*(v-u+g.tau)+∑ i : Fin N, |R i| at hh
  simpa only [R,abs_mul,abs_of_pos g.positive_tau,abs_of_nonneg hκ,
    penaltyVariation] using hh

/-- Scalar tests have no H4 penalty: their increments follow from the exact
marginal equation, which is independent of the zero-factor-mean Galerkin span. -/
theorem momentInterpolant_pointwise_modulus_scalar (s : g.FiniteFourierTrajectory m κ)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (C : ℝ) (hC : 0 ≤ C)
    (hgen : ∀ i : Fin N, |rectIntegral g.initial.Lx g.initial.Ly
      (fun x y => χ x*(s.D i.succ).operator (x,y))| ≤ C)
    (u v : ℝ) (huv : u ≤ v) :
    |s.momentInterpolant (fun z => χ z.1) v-s.momentInterpolant (fun z => χ z.1) u| ≤
      C*(v-u+g.tau) := by
  let J := fun i : Fin N => densityTestPairing g.initial.Lx g.initial.Ly (s.D i.succ).p (fun z => χ z.1)-
    densityTestPairing g.initial.Lx g.initial.Ly (s.D i.castSucc).p (fun z => χ z.1)
  have hj (i : Fin N) : |J i| ≤ g.tau*C+|(0:ℝ)| := by
    dsimp [J]
    rw [s.moment_increment_scalar i χ hχ,abs_mul,abs_of_pos g.positive_tau]
    simpa only [abs_zero,add_zero] using mul_le_mul_of_nonneg_left (hgen i) g.positive_tau.le
  have hh := finiteJumpPath_pointwise_modulus
    (densityTestPairing g.initial.Lx g.initial.Ly (s.D 0).p (fun z => χ z.1))
    g.tau C g.positive_tau.le hC J (fun _ => 0) hj u v huv
  simpa only [J,momentInterpolant,abs_zero,Finset.sum_const_zero,add_zero] using hh
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
