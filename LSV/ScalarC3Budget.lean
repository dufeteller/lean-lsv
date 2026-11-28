import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

open scoped ContDiff BigOperators
set_option autoImplicit false

namespace LSV
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform budgets for the genuine derivatives through order three are
stable under addition. The order-zero bound is included. -/
theorem scalar_C3_add_budget (f g : X → ℝ)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (B D : ℝ)
    (hfb : ∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i f x‖ ≤ B)
    (hgb : ∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    ∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i (fun y => f y + g y) x‖ ≤ B+D := by
  intro i hi x
  have hfi : ContDiff ℝ i f := hf.of_le (by exact_mod_cast hi)
  have hgi : ContDiff ℝ i g := hg.of_le (by exact_mod_cast hi)
  change ‖iteratedFDeriv ℝ i (f+g) x‖ ≤ B+D
  rw [iteratedFDeriv_add_apply hfi.contDiffAt hgi.contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hfb i hi x) (hgb i hi x))

/-- Subtraction has the same budget as addition. -/
theorem scalar_C3_sub_budget (f g : X → ℝ)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (B D : ℝ)
    (hfb : ∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i f x‖ ≤ B)
    (hgb : ∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    ∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i (fun y => f y - g y) x‖ ≤ B+D := by
  intro i hi x
  have hfi : ContDiff ℝ i f := hf.of_le (by exact_mod_cast hi)
  have hgi : ContDiff ℝ i g := hg.of_le (by exact_mod_cast hi)
  change ‖iteratedFDeriv ℝ i (f-g) x‖ ≤ B+D
  rw [iteratedFDeriv_sub_apply hfi.contDiffAt hgi.contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (hfb i hi x) (hgb i hi x))

/-- The binomial Leibniz bound costs at most eight through order three. -/
theorem scalar_C3_mul_budget (f g : X → ℝ)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hfb : ∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i f x‖ ≤ B)
    (hgb : ∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    ∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i (fun y => f y * g y) x‖ ≤ 8*B*D := by
  intro i hi x
  refine (norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast hi)).trans ?_
  calc
    ∑j ∈ Finset.range (i+1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ *
        ‖iteratedFDeriv ℝ (i-j) g x‖
      ≤ ∑j ∈ Finset.range (i+1), (i.choose j : ℝ) * B * D := by
        apply Finset.sum_le_sum
        intro j hj
        have hj3 : j ≤ 3 := by have := Finset.mem_range.mp hj; omega
        have hij3 : i-j ≤ 3 := by omega
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hfb j hj3 x) (Nat.cast_nonneg _))
          (hgb (i-j) hij3 x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB)
    _ ≤ 8*B*D := by
      interval_cases i <;> norm_num [Finset.sum_range_succ, Nat.choose] <;>
        nlinarith [mul_nonneg hB hD]

/-- Scalar multiplication preserves the derivative budget with its exact
absolute scalar factor; no artificial product constant is needed. -/
theorem scalar_C3_const_mul_budget (c : ℝ) (f : X → ℝ)
    (hf : ContDiff ℝ 3 f) (B : ℝ)
    (hfb : ∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    ∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i (fun y => c*f y) x‖ ≤ |c| * B := by
  intro i hi x
  have hfi : ContDiff ℝ i f := hf.of_le (by exact_mod_cast hi)
  change ‖iteratedFDeriv ℝ i (fun y => c • f y) x‖ ≤ |c| * B
  rw [iteratedFDeriv_const_smul_apply' hfi.contDiffAt, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hfb i hi x) (abs_nonneg c)

end
end LSV
