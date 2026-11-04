import LSV.CharacteristicTaylorBound
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Iteration of a complex recursion with a contractive multiplier. -/
theorem complex_contractive_recursion (F : ℕ → ℂ) (a : ℂ)
    (ha : ‖a‖≤1) (N : ℕ) (ε : ℝ) (hε : 0≤ε)
    (hstep : ∀ k<N, ‖F (k+1)-a*F k‖≤ε) :
    ‖F N-a^N*F 0‖≤(N:ℝ)*ε := by
  have h (k : ℕ) (hk : k≤N) : ‖F k-a^k*F 0‖≤(k:ℝ)*ε := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkn : k<N := by omega
      have hi := ih (by omega)
      have he : F (k+1)-a^(k+1)*F 0 =
          (F (k+1)-a*F k)+a*(F k-a^k*F 0) := by rw [pow_succ]; ring
      rw [he]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      have hm := mul_le_mul ha hi (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
      have hs := add_le_add (hstep k hkn) hm
      simp only [one_mul] at hs
      simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] using hs
  exact h N le_rfl

/-- Replace the Euler multiplier by an exact exponential. The error is
quadratic in the nonnegative damping parameter. -/
theorem complex_damping_error (c : ℝ) (hc : 0≤c) (hc1 : c≤1) :
    ‖Complex.exp (-(c:ℂ))-(1-(c:ℂ))‖≤c^2 := by
  have hn : ‖-(c:ℂ)‖=c := by simp [abs_of_nonneg hc]
  have h := Complex.norm_exp_sub_one_sub_id_le (x := -(c:ℂ)) (by rw [hn]; exact hc1)
  rw [hn] at h
  convert h using 1 <;> congr 1 <;> ring

theorem complex_damping_norm (c : ℝ) (hc : 0≤c) :
    ‖Complex.exp (-(c:ℂ))‖≤1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  simpa using neg_nonpos.mpr hc

/-- Uniform subdivision sizes vanish, including a degenerate interval. -/
theorem uniform_mesh_tendsto_zero (L : ℝ) :
    Tendsto (fun n : ℕ => L/((n:ℝ)+1)) atTop (𝓝 0) := by
  simpa only [mul_one_div,mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L

end
end LSV
