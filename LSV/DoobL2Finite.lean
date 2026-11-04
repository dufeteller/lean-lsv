import LSV.ContinuousMartingaleMaximal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The maximum of the first n observations, including zero. -/
def nonnegativeRunningMax {Ω : Type*} (U : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n+1 => fun ω => max (nonnegativeRunningMax U n ω) (U n ω)

theorem nonnegativeRunningMax_nonneg {Ω : Type*} (U : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : 0≤nonnegativeRunningMax U n ω := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem nonnegativeRunningMax_mono {Ω : Type*} (U : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (fun n => nonnegativeRunningMax U n ω) := by
  exact monotone_nat_of_le_succ (fun _ => le_max_left _ _)

theorem le_nonnegativeRunningMax {Ω : Type*} (U : ℕ → Ω → ℝ)
    (n k : ℕ) (hk : k<n) (ω : Ω) : U k ω≤nonnegativeRunningMax U n ω :=
  (le_max_right (nonnegativeRunningMax U k ω) (U k ω)).trans
    (nonnegativeRunningMax_mono U ω (show k+1≤n by omega))

theorem nonnegativeRunningMax_le {Ω : Type*} (U : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (b : ℝ) (hb : 0≤b) (h : ∀ k<n,U k ω≤b) :
    nonnegativeRunningMax U n ω≤b := by
  induction n with
  | zero => exact hb
  | succ n ih => exact max_le (ih (fun k hk => h k (by omega))) (h n (by omega))

theorem nonnegativeRunningMax_stronglyAdapted {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (U : ℕ → Ω → ℝ) (ha : StronglyAdapted ℱ U) :
    StronglyAdapted ℱ (nonnegativeRunningMax U) := by
  intro n
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    exact (((ih.mono (ℱ.mono (Nat.le_succ n))).measurable.max
      ((ha n).mono (ℱ.mono (Nat.le_succ n))).measurable)).stronglyMeasurable

/-- The increment of the running maximum is already known at time n. -/
theorem nonnegativeRunningMax_increment_measurable {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (U : ℕ → Ω → ℝ) (ha : StronglyAdapted ℱ U) (n : ℕ) :
    StronglyMeasurable[ℱ n]
      (fun ω => nonnegativeRunningMax U (n+1) ω-nonnegativeRunningMax U n ω) := by
  have hs := nonnegativeRunningMax_stronglyAdapted ℱ U ha n
  exact ((hs.measurable.max (ha n).measurable).stronglyMeasurable).sub hs

theorem nonnegativeRunningMax_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (U : ℕ → Ω → ℝ) (ha : StronglyAdapted ℱ U) (hU : ∀ n,MemLp (U n) 2 μ)
    (n : ℕ) : MemLp (nonnegativeRunningMax U n) 2 μ := by
  induction n with
  | zero => exact memLp_const 0
  | succ n ih =>
    apply (ih.norm.add (hU n).norm).mono'
      (((nonnegativeRunningMax_stronglyAdapted ℱ U ha (n+1)).mono (ℱ.le _)).aestronglyMeasurable)
    apply ae_of_all
    intro ω
    change |max (nonnegativeRunningMax U n ω) (U n ω)|≤
      |nonnegativeRunningMax U n ω|+|U n ω|
    rw [abs_of_nonneg (show 0≤max (nonnegativeRunningMax U n ω) (U n ω) from
      nonnegativeRunningMax_nonneg U (n+1) ω)]
    exact max_le (by linarith [le_abs_self (nonnegativeRunningMax U n ω),abs_nonneg (U n ω)])
      (by linarith [le_abs_self (U n ω),abs_nonneg (nonnegativeRunningMax U n ω)])

/-- Conditional submartingale monotonicity tested against a nonnegative L2
past variable. Its unboundedness is permitted: product integrability follows
from L2, and the pull-out property supplies the identity. -/
theorem submartingale_nonnegative_L2_weight {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (U : ι → Ω → ℝ) (hU : Submartingale U ℱ μ) (hU2 : ∀ t,MemLp (U t) 2 μ)
    (s t : ι) (hst : s≤t) (H : Ω → ℝ)
    (hH : StronglyMeasurable[ℱ s] H) (hH2 : MemLp H 2 μ) (hH0 : ∀ ω,0≤H ω) :
    (∫ ω,H ω*U s ω ∂μ)≤∫ ω,H ω*U t ω ∂μ := by
  have hip := hH2.integrable_mul (hU2 t)
  have hp := condExp_mul_of_stronglyMeasurable_left hH hip (hU.integrable t)
  rw [← integral_condExp (ℱ.le s) (f:=fun ω => H ω*U t ω)]
  apply integral_mono_ae (hH2.integrable_mul (hU2 s)) integrable_condExp
  filter_upwards [hp,hU.ae_le_condExp hst] with ω he hle
  change condExp (ℱ s) μ (fun ω => H ω*U t ω) ω=
    H ω*condExp (ℱ s) μ (U t) ω at he
  rw [he]
  exact mul_le_mul_of_nonneg_left hle (hH0 ω)

/-- Discrete Doob L2 inequality, proved from submartingale monotonicity.
No maximal moment is assumed: it is derived from the finite coordinate
moments before passing to continuous time. -/
theorem submartingale_runningMax_square_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (U : ℕ → Ω → ℝ) (hU : Submartingale U ℱ μ)
    (hU2 : ∀ n,MemLp (U n) 2 μ) (N : ℕ) :
    (∫ ω,(nonnegativeRunningMax U (N+1) ω)^2 ∂μ)≤4*(∫ ω,(U N ω)^2 ∂μ) := by
  let S := nonnegativeRunningMax U
  have hS (n) : MemLp (S n) 2 μ := nonnegativeRunningMax_memLp_two μ ℱ U hU.stronglyAdapted hU2 n
  have hmain (n : ℕ) (hn : n≤N+1) :
      (∫ ω,(S n ω)^2 ∂μ)≤2*(∫ ω,S n ω*U N ω ∂μ) := by
    induction n with
    | zero => simp [S,nonnegativeRunningMax]
    | succ n ih =>
      let H := fun ω => S (n+1) ω-S n ω
      have hH2 : MemLp H 2 μ := (hS (n+1)).sub (hS n)
      have hH0 (ω) : 0≤H ω := sub_nonneg.mpr (le_max_left _ _)
      have hweight := submartingale_nonnegative_L2_weight μ ℱ U hU hU2 n N (by omega)
        H (nonnegativeRunningMax_increment_measurable ℱ U hU.stronglyAdapted n) hH2 hH0
      have hpoint (ω) : (S (n+1) ω)^2≤(S n ω)^2+2*(H ω*U n ω) := by
        change (max (S n ω) (U n ω))^2≤(S n ω)^2+2*((max (S n ω) (U n ω)-S n ω)*U n ω)
        rcases le_total (U n ω) (S n ω) with h | h
        · rw [max_eq_left h]; ring_nf; exact le_rfl
        · rw [max_eq_right h]; nlinarith [sq_nonneg (U n ω-S n ω)]
      have hineq := integral_mono (hS (n+1)).integrable_sq
        ((hS n).integrable_sq.add ((hH2.integrable_mul (hU2 n)).const_mul 2)) hpoint
      simp only [Pi.add_apply,Pi.mul_apply] at hineq
      rw [integral_add (f:=fun ω => (S n ω)^2) (g:=fun ω => 2*(H ω*U n ω))
          (hS n).integrable_sq ((hH2.integrable_mul (hU2 n)).const_mul 2),
        integral_const_mul] at hineq
      have he : (∫ ω,S (n+1) ω*U N ω ∂μ)=
          (∫ ω,S n ω*U N ω ∂μ)+(∫ ω,H ω*U N ω ∂μ) := by
        rw [← integral_add (f:=fun ω => S n ω*U N ω) (g:=fun ω => H ω*U N ω)
          ((hS n).integrable_mul (hU2 N)) (hH2.integrable_mul (hU2 N))]
        congr 1; funext ω; dsimp [H]; ring
      rw [he]
      linarith [ih (by omega)]
  have hmain' := hmain (N+1) le_rfl
  have hpoint (ω) : 2*(S (N+1) ω*U N ω)≤2*(U N ω)^2+(S (N+1) ω)^2/2 := by
    nlinarith [sq_nonneg (S (N+1) ω-2*U N ω)]
  have hbound := integral_mono (((hS (N+1)).integrable_mul (hU2 N)).const_mul 2)
    (((hU2 N).integrable_sq.const_mul 2).add ((hS (N+1)).integrable_sq.div_const 2)) hpoint
  simp only [Pi.add_apply,Pi.mul_apply] at hbound
  rw [integral_const_mul,integral_add ((hU2 N).integrable_sq.const_mul 2)
    ((hS (N+1)).integrable_sq.div_const 2),integral_const_mul,integral_div] at hbound
  linarith

/-- L2 maximal estimate along any ordered deterministic grid. -/
theorem martingale_grid_square_maximal {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : Martingale X ℱ μ) (hX2 : ∀ t,MemLp (X t) 2 μ)
    (τ : ℕ → ι) (hτ : Monotone τ) (N : ℕ) :
    (∫ ω,(nonnegativeRunningMax (fun k ω => ‖X (τ k) ω‖) (N+1) ω)^2 ∂μ)≤
      4*(∫ ω,(X (τ N) ω)^2 ∂μ) := by
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun k => ℱ (τ k),fun i j hij => ℱ.mono (hτ hij),fun k => ℱ.le (τ k)⟩
  have hM : Martingale (fun k => X (τ k)) 𝒢 μ :=
    ⟨fun k => hX.stronglyMeasurable (τ k),fun i j hij => hX.condExp_ae_eq (hτ hij)⟩
  have h := submartingale_runningMax_square_bound μ 𝒢 (fun k ω => ‖X (τ k) ω‖)
    (martingale_norm_submartingale μ 𝒢 _ hM) (fun k => (hX2 (τ k)).norm) N
  simpa only [Real.norm_eq_abs,sq_abs] using h

end
end LSV
