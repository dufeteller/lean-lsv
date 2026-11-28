import LSV.PlanarAdjointGaussianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- A budget for the genuine spatial derivatives through order three.
This certificate is only bookkeeping: no Gaussian derivative or decay
estimate is included in its fields. -/
structure GaussianProfileC3Bound (f : (ℝ × ℝ) → ℝ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ 3 f
  bound : ∀x, ∀n : ℕ, n ≤ 3 → ‖iteratedFDeriv ℝ n f x‖ ≤ B

namespace GaussianProfileC3Bound
variable {f g : (ℝ × ℝ) → ℝ} {B D : ℝ}

theorem nonnegative (h : GaussianProfileC3Bound f B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound 0 0 (by omega))

theorem mono (h : GaussianProfileC3Bound f B) (hBD : B ≤ D) : GaussianProfileC3Bound f D :=
  ⟨h.smooth, fun x n hn => (h.bound x n hn).trans hBD⟩

theorem const (a : ℝ) : GaussianProfileC3Bound (fun _ => a) |a| := by
  refine ⟨contDiff_const, ?_⟩
  intro x n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  · simp only [iteratedFDeriv_const_of_ne (by omega : n ≠ 0), Pi.zero_apply, norm_zero]
    exact abs_nonneg a

theorem add (hf : GaussianProfileC3Bound f B) (hg : GaussianProfileC3Bound g D) :
    GaussianProfileC3Bound (fun x => f x+g x) (B+D) := by
  refine ⟨hf.smooth.add hg.smooth, ?_⟩
  intro x n hn
  rw [show (fun x => f x+g x) = f+g from rfl,
    iteratedFDeriv_add (hf.smooth.of_le (by exact_mod_cast hn))
      (hg.smooth.of_le (by exact_mod_cast hn))]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound x n hn) (hg.bound x n hn))

theorem neg (hf : GaussianProfileC3Bound f B) :
    GaussianProfileC3Bound (fun x => -f x) B := by
  refine ⟨hf.smooth.neg, ?_⟩
  intro x n hn
  change ‖iteratedFDeriv ℝ n (-f) x‖ ≤ B
  simpa only [iteratedFDeriv_neg, Pi.neg_apply, norm_neg] using hf.bound x n hn

theorem sub (hf : GaussianProfileC3Bound f B) (hg : GaussianProfileC3Bound g D) :
    GaussianProfileC3Bound (fun x => f x-g x) (B+D) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : GaussianProfileC3Bound f B) (hg : GaussianProfileC3Bound g D) :
    GaussianProfileC3Bound (fun x => f x*g x) (8*B*D) := by
  refine ⟨hf.smooth.mul hg.smooth, ?_⟩
  intro x n hn
  have hB := hf.nonnegative
  have hD := hg.nonnegative
  apply (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x (by exact_mod_cast hn)).trans
  calc
    ∑i ∈ Finset.range (n+1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (n-i) g x‖ ≤
      ∑i ∈ Finset.range (n+1), (n.choose i : ℝ)*B*D := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        gcongr
        · exact hf.bound x i (hin.trans hn)
        · exact hg.bound x (n-i) (Nat.sub_le _ _ |>.trans hn)
    _ ≤ 8*B*D := by
      interval_cases n <;> norm_num [Finset.sum_range_succ] <;> nlinarith [mul_nonneg hB hD]

theorem const_mul (hf : GaussianProfileC3Bound f B) (a : ℝ) :
    GaussianProfileC3Bound (fun x => a*f x) (|a| * B) := by
  refine ⟨contDiff_const.mul hf.smooth, ?_⟩
  intro x n hn
  have hc := (hf.smooth.of_le (show (n : ℕ∞ω) ≤ 3 by exact_mod_cast hn)).contDiffAt (x:=x)
  rw [show (fun x => a*f x) = a • f from rfl, iteratedFDeriv_const_smul_apply hc, norm_smul]
  exact mul_le_mul_of_nonneg_left (hf.bound x n hn) (abs_nonneg a)

theorem finite_sum {ι : Type*} [Fintype ι] (F : ι → (ℝ × ℝ) → ℝ)
    (hF : ∀i, GaussianProfileC3Bound (F i) B) :
    GaussianProfileC3Bound (fun x => ∑i, F i x) ((Fintype.card ι : ℝ)*B) := by
  refine ⟨ContDiff.sum (fun i _ => (hF i).smooth), ?_⟩
  intro x n hn
  rw [iteratedFDeriv_sum (fun i _ => (hF i).smooth.of_le (by exact_mod_cast hn))]
  simp only [Finset.sum_apply]
  calc
    _ ≤ ∑i : ι, ‖iteratedFDeriv ℝ n (F i) x‖ := norm_sum_le _ _
    _ ≤ ∑i : ι, B := Finset.sum_le_sum (fun i _ => (hF i).bound x n hn)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

end GaussianProfileC3Bound

/-- The derivative of every order of the scalar exponential has its
actual value as operator norm. -/
theorem gaussianProfile_exp_iterated_norm (n : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ n Real.exp u‖ = Real.exp u := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have he := congrFun (iteratedDeriv_exp_const_mul n 1) u
  simpa only [one_mul, one_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)] using congrArg norm he

/-- C3 composition with the exponential retains the actual Gaussian
factor. Bounding it by one here would lose the integrable spatial tail. -/
theorem gaussianProfileC3_exp_bound (q : (ℝ × ℝ) → ℝ) (B : ℝ)
    (hq : GaussianProfileC3Bound q B) (x : ℝ × ℝ) (n : ℕ) (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (fun y => Real.exp (q y)) x‖ ≤
      6*(1+B)^3*Real.exp (q x) := by
  have hB := hq.nonnegative
  have h1 : 1 ≤ 1+B := by linarith
  have hd (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i q x‖ ≤ (1+B)^i := by
    apply (hq.bound x i (hin.trans hn)).trans
    exact (by linarith : B ≤ 1+B).trans (le_self_pow₀ h1 (by omega))
  have h := norm_iteratedFDeriv_comp_le (show ContDiff ℝ 3 Real.exp from Real.contDiff_exp) hq.smooth
    (show (n : ℕ∞ω) ≤ 3 by exact_mod_cast hn) x
    (C:=Real.exp (q x)) (D:=1+B)
    (fun i _ => (gaussianProfile_exp_iterated_norm i (q x)).le) hd
  have hfac : (n.factorial : ℝ) ≤ 6 := by
    exact_mod_cast (Nat.factorial_le hn : n.factorial ≤ Nat.factorial 3)
  have hpow : (1+B)^n ≤ (1+B)^3 := pow_le_pow_right₀ h1 hn
  exact h.trans (by
    have hm := mul_le_mul hfac hpow (by positivity : 0 ≤ (1+B)^n) (by norm_num : (0:ℝ)≤6)
    nlinarith [Real.exp_pos (q x)])

/-- Multiplication by a bounded C3 prefactor preserves the exponential
factor in the derivative bound. -/
theorem gaussianProfileC3_mul_exp_bound (p q : (ℝ × ℝ) → ℝ) (P B : ℝ)
    (hp : GaussianProfileC3Bound p P) (hq : GaussianProfileC3Bound q B)
    (x : ℝ × ℝ) (n : ℕ) (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (fun y => p y*Real.exp (q y)) x‖ ≤
      48*P*(1+B)^3*Real.exp (q x) := by
  have hP := hp.nonnegative
  have hB := hq.nonnegative
  let D := 6*(1+B)^3*Real.exp (q x)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply (norm_iteratedFDeriv_mul_le hp.smooth hq.smooth.exp x (by exact_mod_cast hn)).trans
  calc
    ∑i ∈ Finset.range (n+1), (n.choose i : ℝ)*‖iteratedFDeriv ℝ i p x‖*
        ‖iteratedFDeriv ℝ (n-i) (fun y => Real.exp (q y)) x‖ ≤
      ∑i ∈ Finset.range (n+1), (n.choose i : ℝ)*P*D := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact hp.bound x i (hin.trans hn)
      · exact gaussianProfileC3_exp_bound q B hq x (n-i) ((Nat.sub_le _ _).trans hn)
    _ ≤ 8*P*D := by
      interval_cases n <;> norm_num [Finset.sum_range_succ] <;> nlinarith [mul_nonneg hP hD]
    _ = _ := by dsimp [D]; ring

end
end LSV
