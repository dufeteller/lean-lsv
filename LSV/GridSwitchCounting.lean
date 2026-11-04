import LSV.PeriodicOccupationWeakExistence
import Mathlib.Order.Interval.Finset.Fin

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Number of actual grid switches in a time interval. The one-cell error
is explicit and valid even when the interval crosses either time boundary. -/
theorem grid_switch_count_bound {N : ℕ} (τ : ℝ) (hτ : 0 ≤ τ)
    (s t : ℝ) (hst : s ≤ t) :
    ((Finset.univ.filter (fun i : Fin N => s ≤ (i.val:ℝ)*τ ∧ (i.val:ℝ)*τ < t)).card:ℝ)*τ ≤
      t-s+τ := by
  classical
  let J := Finset.univ.filter (fun i : Fin N => s ≤ (i.val:ℝ)*τ ∧ (i.val:ℝ)*τ < t)
  change (J.card:ℝ)*τ ≤ _
  by_cases hJ : J.Nonempty
  · let a := J.min' hJ
    let b := J.max' hJ
    have ha : a ∈ J := J.min'_mem hJ
    have hb : b ∈ J := J.max'_mem hJ
    have hab : a ≤ b := J.min'_le b hb
    have hsub : J ⊆ Finset.Icc a b := by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨J.min'_le i hi,J.le_max' i hi⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Icc] at hcard
    have habv : a.val ≤ b.val := hab
    have hnat : a.val ≤ b.val+1 := by omega
    have hc := (Nat.cast_le (α := ℝ)).mpr hcard
    rw [Nat.cast_sub hnat,Nat.cast_add,Nat.cast_one] at hc
    have hmul := mul_le_mul_of_nonneg_right hc hτ
    have hleft : s ≤ (a.val:ℝ)*τ := (Finset.mem_filter.mp ha).2.1
    have hright : (b.val:ℝ)*τ < t := (Finset.mem_filter.mp hb).2.2
    nlinarith
  · have he : J=∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    rw [he]
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    linarith

theorem rightHeaviside_ordered_difference (a s t : ℝ) (hst : s ≤ t) :
    rightHeaviside a t-rightHeaviside a s = if s ≤ a ∧ a < t then 1 else 0 := by
  by_cases hs : a < s
  · have ht : a < t := hs.trans_le hst
    simp [rightHeaviside,hs,ht,not_le.mpr hs]
  · have hsa : s ≤ a := le_of_not_gt hs
    by_cases ht : a < t <;> simp [rightHeaviside,hs,ht,hsa]

/-- Actual jump paths have a pointwise modulus whenever their jumps have a
bounded generator part and a summable error part. No continuity of a jump
path or time-translation premise is assumed. -/
theorem finiteJumpPath_pointwise_modulus {N : ℕ} (E0 τ C : ℝ) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (jump error : Fin N → ℝ) (hj : ∀ i, |jump i| ≤ τ*C+|error i|)
    (s t : ℝ) (hst : s ≤ t) :
    |finiteJumpPath E0 (fun i : Fin N => (i.val:ℝ)*τ) jump t-
      finiteJumpPath E0 (fun i : Fin N => (i.val:ℝ)*τ) jump s| ≤
      C*(t-s+τ)+∑ i : Fin N, |error i| := by
  classical
  let J := Finset.univ.filter (fun i : Fin N => s ≤ (i.val:ℝ)*τ ∧ (i.val:ℝ)*τ < t)
  have he : finiteJumpPath E0 (fun i : Fin N => (i.val:ℝ)*τ) jump t-
      finiteJumpPath E0 (fun i : Fin N => (i.val:ℝ)*τ) jump s = ∑ i ∈ J, jump i := by
    unfold finiteJumpPath
    have hh : (∑ i : Fin N, jump i*rightHeaviside ((i.val:ℝ)*τ) t)-
        (∑ i : Fin N, jump i*rightHeaviside ((i.val:ℝ)*τ) s) =
        ∑ i : Fin N, jump i*(rightHeaviside ((i.val:ℝ)*τ) t-rightHeaviside ((i.val:ℝ)*τ) s) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [show E0+(∑ i : Fin N, jump i*rightHeaviside ((i.val:ℝ)*τ) t)-
      (E0+∑ i : Fin N, jump i*rightHeaviside ((i.val:ℝ)*τ) s) =
      (∑ i : Fin N, jump i*rightHeaviside ((i.val:ℝ)*τ) t)-
      (∑ i : Fin N, jump i*rightHeaviside ((i.val:ℝ)*τ) s) by ring,hh]
    simp_rw [rightHeaviside_ordered_difference _ s t hst]
    simp [J,Finset.sum_filter]
  rw [he]
  have h1 := Finset.abs_sum_le_sum_abs (s := J) (f := jump)
  have h2 := Finset.sum_le_sum (s := J) (fun i _ => hj i)
  have h3 : (∑ i ∈ J, |error i|) ≤ ∑ i : Fin N, |error i| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun i _ _ => abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left (grid_switch_count_bound (N := N) τ hτ s t hst) hC
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h2
  change C*((J.card:ℝ)*τ) ≤ C*(t-s+τ) at h4
  nlinarith
end
end LSV
