import LSV.ActualTemporalPenaltyLimit
import LSV.Classical.SelectedFiniteDensitySequence

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The actual accumulated penalty vanishes on the selected solved sequence,
by its stored energy budget and the actual diagonal parameter. -/
theorem actual_penalty_variation_tendsto (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun n => (S.trajectory n).penaltyVariation φ) atTop (𝓝 0) := by
  exact h4_penalty_tendsto_zero g.initial.Lx g.initial.Ly g.T S.R
    (fun n => n+1) (fun n => g.tau (n+1)) diagonalPenalty
    (fun n => (g.tau_positive _ (Nat.succ_pos n)).le)
    (fun n => (diagonalPenalty_positive n).le) diagonalPenalty_tendsto
    (fun n => g.total_grid_time _ (Nat.succ_pos n)) φ hφ
    (fun n i => finiteEntropyPotential
      ((g.toScalarGrid (n+1) (Nat.succ_pos n)).basisFunctions n) ((S.trajectory n).c i))
    (fun n i => finiteEntropyPotential_smooth _
      (fun j => ((g.toScalarGrid (n+1) (Nat.succ_pos n)).basis_profile n j).1) _)
    S.penalty_budget

def temporalPenalty (n : ℕ) (β : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i : Fin (n+1), g.tau (n+1) * diagonalPenalty n *
    β ((i.val:ℝ)*g.tau (n+1)) * h4Pairing g.initial.Lx g.initial.Ly φ
      (finiteEntropyPotential ((g.toScalarGrid (n+1) (Nat.succ_pos n)).basisFunctions n)
        ((S.trajectory n).c i))

/-- Continuous temporal tests need no additional vanishing-residual premise:
their left endpoint samples are uniformly bounded on the fixed time interval. -/
theorem actual_temporal_penalty_tendsto (β : ℝ → ℝ) (hβ : Continuous β)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun n => S.temporalPenalty n β φ) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hβ.continuousOn : ContinuousOn β (Icc 0 g.T))
  let B : ℝ := |C|
  have hB : 0 ≤ B := abs_nonneg C
  have hb n (i : Fin (n+1)) : |β ((i.val:ℝ)*g.tau (n+1))| ≤ B := by
    have ht : (i.val:ℝ)*g.tau (n+1) ∈ Icc 0 g.T := by
      have hp := g.tau_positive (n+1) (Nat.succ_pos n)
      have hi : (i.val:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast i.isLt.le
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hp.le, ?_⟩
      calc
        _ ≤ ((n+1:ℕ):ℝ)*g.tau (n+1) := mul_le_mul_of_nonneg_right hi hp.le
        _ = g.T := g.total_grid_time _ (Nat.succ_pos n)
    have hh : |β ((i.val:ℝ)*g.tau (n+1))| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC _ ht
    exact hh.trans (le_abs_self C)
  have hbound n : |S.temporalPenalty n β φ| ≤ B * (S.trajectory n).penaltyVariation φ := by
    unfold temporalPenalty PeriodicScalarGrid.FiniteFourierTrajectory.penaltyVariation
    calc
      _ ≤ ∑ i : Fin (n+1), |g.tau (n+1)*diagonalPenalty n*
        β ((i.val:ℝ)*g.tau (n+1))*h4Pairing g.initial.Lx g.initial.Ly φ
          (finiteEntropyPotential ((g.toScalarGrid (n+1) (Nat.succ_pos n)).basisFunctions n)
            ((S.trajectory n).c i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (n+1), B * (g.tau (n+1)*diagonalPenalty n*
        |h4Pairing g.initial.Lx g.initial.Ly φ
          (finiteEntropyPotential ((g.toScalarGrid (n+1) (Nat.succ_pos n)).basisFunctions n)
            ((S.trajectory n).c i))|) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [abs_mul, abs_of_pos (g.tau_positive _ (Nat.succ_pos n)),
          abs_of_pos (diagonalPenalty_positive n)]
        have hh := mul_le_mul_of_nonneg_right (hb n i)
          (mul_nonneg (mul_nonneg (g.tau_positive _ (Nat.succ_pos n)).le
            (diagonalPenalty_positive n).le) (abs_nonneg
              (h4Pairing g.initial.Lx g.initial.Ly φ
                (finiteEntropyPotential ((g.toScalarGrid (n+1) (Nat.succ_pos n)).basisFunctions n)
                  ((S.trajectory n).c i)))))
        nlinarith
      _ = _ := by rw [Finset.mul_sum]; rfl
  apply squeeze_zero_norm' (Filter.Eventually.of_forall (fun n => by
    simpa only [Real.norm_eq_abs] using hbound n))
  simpa only [mul_zero] using (S.actual_penalty_variation_tendsto φ hφ).const_mul B

end ClassicalSelectedFiniteDensitySequence
end
end LSV
