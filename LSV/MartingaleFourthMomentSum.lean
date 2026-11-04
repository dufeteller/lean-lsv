import LSV.FourthMomentAddition
import LSV.QuadraticPartitionOrthogonality

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A fourth-moment estimate for adapted martingale differences. The bound
is quadratic in the sum of the square roots of the increment fourth moments. -/
theorem conditional_zero_partition_fourth_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (τ : ℕ → ι) (hτ : Monotone τ) (X : ℕ → Ω → ℝ)
    (ha : ∀ k, StronglyMeasurable[ℱ (τ (k+1))] (X k))
    (hi : ∀ k, Integrable (X k) μ)
    (h4 : ∀ k, Integrable (fun ω => (X k ω)^4) μ)
    (hz : ∀ k, condExp (ℱ (τ k)) μ (X k)=ᵐ[μ] (fun _ => 0))
    (B : ℕ → ℝ) (hB : ∀ k, 0≤B k)
    (hb : ∀ k, (∫ ω,(X k ω)^4 ∂μ)≤B k) (N : ℕ) :
    Integrable (fun ω => (∑ k∈Finset.range N,X k ω)^4) μ ∧
    (∫ ω,(∑ k∈Finset.range N,X k ω)^4 ∂μ)≤
      (4*∑ k∈Finset.range N,Real.sqrt (B k))^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    let S : Ω → ℝ := fun ω => ∑ k∈Finset.range N,X k ω
    have hS : StronglyMeasurable[ℱ (τ N)] S := by
      dsimp only [S]
      apply Finset.stronglyMeasurable_fun_sum
      intro k hk
      exact (ha k).mono (ℱ.mono (hτ (show k+1≤N by simpa using Finset.mem_range.mp hk)))
    have hc := integral_cubic_mul_zero_of_condExp μ (ℱ (τ N)) (ℱ.le _) S (X N)
      hS ((ha N).mono (ℱ.le _)).aestronglyMeasurable (hi N) ih.1 (h4 N) (hz N)
    have hsnon : 0≤4*∑ k∈Finset.range N,Real.sqrt (B k) := by positivity
    have hh := fourth_moment_add_zero_cubic μ S (X N)
      (hS.mono (ℱ.le _)).aestronglyMeasurable ((ha N).mono (ℱ.le _)).aestronglyMeasurable
      ih.1 (h4 N) hc ((4*∑ k∈Finset.range N,Real.sqrt (B k))^2) (B N)
      (sq_nonneg _) (hB N) ih.2 (hb N)
    rw [Real.sqrt_sq hsnon] at hh
    have he : (4*∑ k∈Finset.range N,Real.sqrt (B k)+4*Real.sqrt (B N))^2=
        (4*∑ k∈Finset.range (N+1),Real.sqrt (B k))^2 := by
      rw [Finset.sum_range_succ,mul_add]
    rw [he] at hh
    simpa only [Finset.sum_range_succ,S] using hh

end
end LSV
