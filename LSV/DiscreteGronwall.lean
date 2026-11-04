import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open scoped BigOperators
set_option autoImplicit false
namespace LSV

/-- A finite discrete Gronwall inequality with no assumption on indices
beyond the stated horizon. The source is a constant error budget. -/
theorem finite_discrete_gronwall (u : ℕ → ℝ) (N : ℕ) (e c : ℝ)
    (he : 0≤e) (hc : 0≤c)
    (hu : ∀ k≤N,u k≤e+c*∑ j∈Finset.range k,u j) :
    ∀ k≤N,u k≤e*(1+c)^k := by
  have hb : ∀ k≤N,e+c*∑ j∈Finset.range k,u j≤e*(1+c)^k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hkN : k≤N := by omega
      have h := mul_le_mul_of_nonneg_left (hu k hkN) hc
      have hh := mul_le_mul_of_nonneg_left (ih hkN) (by positivity : 0≤1+c)
      rw [Finset.sum_range_succ,pow_succ]
      nlinarith
  exact fun k hk => (hu k hk).trans (hb k hk)

/-- Exponential form useful when c is a Lipschitz constant times the mesh. -/
theorem finite_discrete_gronwall_exp (u : ℕ → ℝ) (N : ℕ) (e c : ℝ)
    (he : 0≤e) (hc : 0≤c)
    (hu : ∀ k≤N,u k≤e+c*∑ j∈Finset.range k,u j) :
    ∀ k≤N,u k≤e*Real.exp (c*k) := by
  intro k hk
  have hb := finite_discrete_gronwall u N e c he hc hu k hk
  have hec : 1+c≤Real.exp c := by linarith [Real.add_one_le_exp c]
  have hp := pow_le_pow_left₀ (by positivity : 0≤1+c) hec k
  rw [← Real.exp_nat_mul] at hp
  exact hb.trans (mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using hp) he)

end LSV
