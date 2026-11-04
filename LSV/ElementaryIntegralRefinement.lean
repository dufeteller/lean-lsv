import LSV.ElementaryMartingaleProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

theorem elementaryMartingaleIntegral_memLp_two {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : ι → Ω → ℝ) (hM2 : ∀ t, MemLp (M t) 2 μ)
    (τ : ℕ → ι) (H : ℕ → Ω → ℝ) (N : ℕ)
    (hH : ∀ k<N, AEStronglyMeasurable (H k) μ) (C : ℝ) (hb : ∀ k<N, ∀ ω, |H k ω|≤C) :
    MemLp (elementaryMartingaleIntegral M τ H N) 2 μ := by
  apply memLp_finsetSum
  intro k hk
  exact memLp_two_bounded_mul μ _ _ ((hM2 _).sub (hM2 _))
    (hH k (Finset.mem_range.mp hk)) C (hb k (Finset.mem_range.mp hk))

theorem elementaryMartingaleIntegral_sub {Ω ι : Type*} (M : ι → Ω → ℝ)
    (τ : ℕ → ι) (H G : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    elementaryMartingaleIntegral M τ H N ω-elementaryMartingaleIntegral M τ G N ω=
      elementaryMartingaleIntegral M τ (fun k ω => H k ω-G k ω) N ω := by
  simp only [elementaryMartingaleIntegral,sub_mul,Finset.sum_sub_distrib]

/-- Inserting equally many deterministic subintervals does not change an
elementary integral. This is a pathwise finite-sum identity. -/
theorem elementaryMartingaleIntegral_refine {Ω ι : Type*} (M : ι → Ω → ℝ)
    (τ : ℕ → ι) (H : ℕ → Ω → ℝ) (N m : ℕ) (hm : 0<m) (ω : Ω) :
    elementaryMartingaleIntegral M τ (fun j => H (j/m)) (N*m) ω=
      elementaryMartingaleIntegral M (fun k => τ (k*m)) H N ω := by
  unfold elementaryMartingaleIntegral
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]
    congr 1
    have hdiv (j : ℕ) (hj : j∈Finset.range m) : (N*m+j)/m=N := by
      rw [Nat.mul_comm N m,Nat.mul_add_div hm]
      simp only [Nat.div_eq_of_lt (Finset.mem_range.mp hj),add_zero]
    calc
      _ = ∑ j∈Finset.range m, H N ω*(M (τ (N*m+(j+1))) ω-M (τ (N*m+j)) ω) := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp only
        rw [hdiv j hj]
        simp only [Nat.add_assoc]
      _ = H N ω*(∑ j∈Finset.range m, (M (τ (N*m+(j+1))) ω-M (τ (N*m+j)) ω)) := by
        rw [Finset.mul_sum]
      _ = H N ω*(M (τ ((N+1)*m)) ω-M (τ (N*m)) ω) := by
        rw [Finset.sum_range_sub (fun j => M (τ (N*m+j)) ω)]
        simp only [Nat.add_zero,Nat.add_mul,Nat.one_mul]

/-- Isometry for the difference of two representations on different uniform
grids, proved by lifting both onto an explicitly supplied common refinement. -/
theorem elementaryMartingaleIntegral_refined_difference_isometry
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) ℱ μ)
    (hM2 : ∀ t, MemLp (M t) 2 μ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H G : ℕ → Ω → ℝ) (N L p q : ℕ) (hp : 0<p) (hq : 0<q) (hgrid : N*p=L*q)
    (hH : ∀ k, StronglyMeasurable[ℱ (τ (k*p))] (H k))
    (hG : ∀ k, StronglyMeasurable[ℱ (τ (k*q))] (G k))
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D) (hbH : ∀ k ω, |H k ω|≤C) (hbG : ∀ k ω, |G k ω|≤D) :
    (∫ ω, (elementaryMartingaleIntegral M (fun k => τ (k*p)) H N ω-
      elementaryMartingaleIntegral M (fun k => τ (k*q)) G L ω)^2 ∂μ)=
      ∑ j∈Finset.range (N*p), ∫ ω, (H (j/p) ω-G (j/q) ω)^2*
        (A (τ (j+1)) ω-A (τ j) ω) ∂μ := by
  have he (ω : Ω) : elementaryMartingaleIntegral M (fun k => τ (k*p)) H N ω-
      elementaryMartingaleIntegral M (fun k => τ (k*q)) G L ω=
      elementaryMartingaleIntegral M τ (fun j ω => H (j/p) ω-G (j/q) ω) (N*p) ω := by
    rw [← elementaryMartingaleIntegral_refine M τ H N p hp ω,
      ← elementaryMartingaleIntegral_refine M τ G L q hq ω,← hgrid,
      elementaryMartingaleIntegral_sub]
  simp_rw [he]
  refine elementaryMartingaleIntegral_isometry μ ℱ M A hM hQ hM2 τ hτ _ (N*p) ?_ (C+D) (add_nonneg hC hD) ?_
  · intro j hj
    exact ((hH (j/p)).mono (ℱ.mono (hτ (Nat.div_mul_le_self j p)))).sub
      ((hG (j/q)).mono (ℱ.mono (hτ (Nat.div_mul_le_self j q))))
  · intro j hj ω
    exact (abs_sub _ _).trans (add_le_add (hbH _ ω) (hbG _ ω))

end
end LSV
