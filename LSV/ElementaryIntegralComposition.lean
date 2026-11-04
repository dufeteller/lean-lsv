import LSV.ElementaryMartingaleProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The increment of an elementary integral on one of its own cells is
exactly its predictable coefficient times the integrator increment. -/
theorem elementaryMartingaleProcess_grid_increment {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H : ℕ → Ω → ℝ) (N k : ℕ) (hk : k<N) (ω : Ω) :
    elementaryMartingaleProcess M τ H N (τ (k+1)) ω-
      elementaryMartingaleProcess M τ H N (τ k) ω=
        H k ω*(M (τ (k+1)) ω-M (τ k) ω) := by
  simp only [elementaryMartingaleProcess,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · simp only [elementaryMartingaleSegment,min_self,
      min_eq_right (hτ (Nat.le_succ k)),min_eq_left (hτ (Nat.le_succ k)),sub_self,mul_zero,sub_zero]
  · intro j hj hjk
    rcases lt_or_gt_of_ne hjk with hjk|hkj
    · have h1 := hτ (Nat.succ_le_of_lt hjk)
      have h2 := hτ hjk.le
      have h3 := hτ (show j+1≤k+1 by omega)
      have h4 := hτ (show j≤k+1 by omega)
      simp only [elementaryMartingaleSegment,min_eq_right h1,min_eq_right h2,
        min_eq_right h3,min_eq_right h4,sub_self]
    · have h1 := hτ (Nat.succ_le_of_lt hkj)
      have h2 := hτ hkj.le
      have h3 := hτ (show k+1≤j+1 by omega)
      have h4 := hτ (show k≤j+1 by omega)
      simp only [elementaryMartingaleSegment,min_eq_left h1,min_eq_left h2,
        min_eq_left h3,min_eq_left h4,sub_self,mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hk)).elim

/-- Associativity of two elementary integrals on the same deterministic grid. -/
theorem elementaryMartingaleIntegral_same_grid_comp {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H G : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    elementaryMartingaleIntegral (elementaryMartingaleProcess M τ H N) τ G N ω=
      elementaryMartingaleIntegral M τ (fun k ω => G k ω*H k ω) N ω := by
  unfold elementaryMartingaleIntegral
  apply Finset.sum_congr rfl
  intro k hk
  rw [elementaryMartingaleProcess_grid_increment M τ hτ H N k (Finset.mem_range.mp hk) ω]
  ring

/-- Reciprocal predictable coefficients exactly recover the original
increment before taking any stochastic-integral limit. -/
theorem elementaryMartingaleIntegral_same_grid_inverse {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H G : ℕ → Ω → ℝ) (N : ℕ)
    (hrecip : ∀ k<N,∀ ω,G k ω*H k ω=1) (ω : Ω) :
    elementaryMartingaleIntegral (elementaryMartingaleProcess M τ H N) τ G N ω=
      M (τ N) ω-M (τ 0) ω := by
  rw [elementaryMartingaleIntegral_same_grid_comp M τ hτ H G N ω]
  simp only [elementaryMartingaleIntegral]
  calc
    _ = ∑ k∈Finset.range N,(M (τ (k+1)) ω-M (τ k) ω) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hrecip k (Finset.mem_range.mp hk) ω,one_mul]
    _ = _ := Finset.sum_range_sub (fun k => M (τ k) ω) N

end
end LSV
