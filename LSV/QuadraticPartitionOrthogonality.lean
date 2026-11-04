import LSV.MartingaleQuadraticIncrement

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

theorem integral_sq_sum_of_orthogonal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (N : ℕ)
    (hX : ∀ k<N,MemLp (X k) 2 μ)
    (ho : ∀ i<N,∀ j<N,i≠j→(∫ z,X i z*X j z ∂μ)=0) :
    (∫ z,(∑ k∈Finset.range N,X k z)^2 ∂μ)=∑ k∈Finset.range N,∫ z,(X k z)^2 ∂μ := by
  have he (z : Ω) : (∑ k∈Finset.range N,X k z)^2=
      ∑ i∈Finset.range N,∑ j∈Finset.range N,X i z*X j z := by
    rw [pow_two,Finset.sum_mul_sum]
  have hp (i : ℕ) (hi : i<N) (j : ℕ) (hj : j<N) : Integrable (fun z=>X i z*X j z) μ :=
    (hX i hi).integrable_mul (hX j hj)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i hi=>integrable_finsetSum _ (fun j hj=>
    hp i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j hj=>hp i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))]
  rw [Finset.sum_eq_single i]
  · simp only [pow_two]
  · intro j hj hji
    exact ho i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) (Ne.symm hji)
  · exact fun hn=>(hn hi).elim

/-- Martingale differences at successive partition times are orthogonal.
This supplies the cancellation needed for quadratic sums, not just first moments. -/
theorem conditional_zero_partition_orthogonal {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (τ : ℕ → ι) (hτ : Monotone τ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (hX : ∀ k<N,MemLp (X k) 2 μ)
    (ha : ∀ k<N,StronglyMeasurable[ℱ (τ (k+1))] (X k))
    (hz : ∀ k<N,condExp (ℱ (τ k)) μ (X k)=ᵐ[μ] (fun _=>0)) :
    ∀ i<N,∀ j<N,i≠j→(∫ z,X i z*X j z ∂μ)=0 := by
  have hij (i j : ℕ) (hi : i<N) (hj : j<N) (hlt : i<j) : (∫ z,X i z*X j z ∂μ)=0 := by
    have hx := (ha i hi).mono (ℱ.mono (hτ (show i+1≤j by omega)))
    have hc := condExp_mul_of_stronglyMeasurable_left hx
      ((hX i hi).integrable_mul (hX j hj)) ((hX j hj).integrable (by norm_num))
    have he : condExp (ℱ (τ j)) μ (fun z=>X i z*X j z)=ᵐ[μ] (fun _=>0) := by
      filter_upwards [hc,hz j hj] with z hc hz
      change condExp (ℱ (τ j)) μ (fun z=>X i z*X j z) z=X i z*condExp (ℱ (τ j)) μ (X j) z at hc
      rw [hc,hz,mul_zero]
    have he' := integral_congr_ae he
    rw [integral_condExp (ℱ.le (τ j)),integral_zero] at he'
    exact he'
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact hij i j hi hj hl
  · simpa only [mul_comm] using hij j i hj hi hl

end
end LSV
