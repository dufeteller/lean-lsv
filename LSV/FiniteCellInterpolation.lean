import LSV.PeriodicTestDescent
import Mathlib.Order.Interval.Set.Union

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def gridTimeCell {N : ℕ} (τ : ℝ) (i : Fin N) : Set ℝ :=
  Ioc ((i.val:ℝ)*τ) (((i.val:ℝ)+1)*τ)

/-- The actual half-open time cells are disjoint, including their endpoints. -/
theorem gridTimeCell_unique {N : ℕ} (τ : ℝ) (hτ : 0 < τ) (i j : Fin N) (t : ℝ)
    (hi : t ∈ gridTimeCell τ i) (hj : t ∈ gridTimeCell τ j) : i=j := by
  have hie : (i.val:ℝ)*τ < t ∧ t ≤ ((i.val:ℝ)+1)*τ := hi
  have hje : (j.val:ℝ)*τ < t ∧ t ≤ ((j.val:ℝ)+1)*τ := hj
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · have hc : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast hij
    have hm := mul_le_mul_of_nonneg_right hc hτ.le
    linarith
  · have hc : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast hji
    have hm := mul_le_mul_of_nonneg_right hc hτ.le
    linarith

theorem gridTimeCell_subset {N : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (i : Fin N) :
    gridTimeCell τ i ⊆ Ioc 0 ((N:ℝ)*τ) := by
  intro t ht
  have hc : (i.val:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast i.isLt
  have h0 := mul_nonneg (Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val) hτ
  have hm := mul_le_mul_of_nonneg_right hc hτ
  exact ⟨h0.trans_lt ht.1,ht.2.trans hm⟩

/-- Coverage is proved from consecutive intervals, without rounding a real
time or supplying an endpoint-selection function as extra data. -/
theorem gridTimeCell_cover {N : ℕ} (τ : ℝ) (t : ℝ) (ht : t ∈ Ioc 0 ((N:ℝ)*τ)) :
    ∃ i : Fin N, t ∈ gridTimeCell τ i := by
  have hc := Ioc_subset_biUnion_Ioc N (fun n => (n:ℝ)*τ)
  have hh : t ∈ ⋃ i ∈ Finset.range N, Ioc ((i:ℝ)*τ) (((i+1:ℕ):ℝ)*τ) := by
    apply hc
    simpa only [Nat.cast_zero,zero_mul] using ht
  rcases mem_iUnion.mp hh with ⟨i,hi⟩
  rcases mem_iUnion.mp hi with ⟨hi,hcell⟩
  refine ⟨⟨i,Finset.mem_range.mp hi⟩,?_⟩
  simpa only [gridTimeCell,Nat.cast_add,Nat.cast_one] using hcell

/-- Zero time extension of the actual endpoint values. -/
def finiteCellStep {N : ℕ} (τ : ℝ) (U : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (gridTimeCell τ i).indicator (fun _ => U i) t

theorem finiteCellStep_on_cell {N : ℕ} (τ : ℝ) (hτ : 0 < τ) (U : Fin N → ℝ)
    (i : Fin N) (t : ℝ) (ht : t ∈ gridTimeCell τ i) : finiteCellStep τ U t=U i := by
  unfold finiteCellStep
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem ht _
  · intro j _ hji
    have hn : t ∉ gridTimeCell τ j := fun hj => hji (gridTimeCell_unique τ hτ j i t hj ht)
    exact Set.indicator_of_notMem hn _
  · simp

theorem finiteCellStep_outside {N : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (U : Fin N → ℝ)
    (t : ℝ) (ht : t ∉ Ioc 0 ((N:ℝ)*τ)) : finiteCellStep τ U t=0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact Set.indicator_of_notMem (fun hi => ht (gridTimeCell_subset τ hτ i hi)) _

theorem finiteCellStep_integrable {N : ℕ} (τ : ℝ) (U : Fin N → ℝ) :
    Integrable (finiteCellStep τ U) volume := by
  apply integrable_finsetSum
  intro i _
  exact (integrableOn_const (s := gridTimeCell τ i) (C := U i) (by simp [gridTimeCell])).integrable_indicator measurableSet_Ioc

/-- The exact Bochner integral keeps the cell length tau and ordinary
Lebesgue measure; endpoint conventions do not create a time-zero atom. -/
theorem finiteCellStep_integral {N : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (U : Fin N → ℝ) :
    (∫ t, finiteCellStep τ U t)=∑ i, τ*U i := by
  unfold finiteCellStep
  rw [integral_finsetSum Finset.univ (fun i _ =>
    (integrableOn_const (s := gridTimeCell τ i) (C := U i) (by simp [gridTimeCell])).integrable_indicator measurableSet_Ioc)]
  apply Finset.sum_congr rfl
  intro i _
  unfold gridTimeCell
  rw [integral_indicator measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le (by nlinarith : (i.val:ℝ)*τ ≤ ((i.val:ℝ)+1)*τ),intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem finiteCellStep_nonnegative {N : ℕ} (τ : ℝ) (U : Fin N → ℝ)
    (hU : ∀ i, 0 ≤ U i) (t : ℝ) : 0 ≤ finiteCellStep τ U t := by
  apply Finset.sum_nonneg
  intro i _
  exact Set.indicator_nonneg (fun _ _ => hU i) t
end
end LSV
