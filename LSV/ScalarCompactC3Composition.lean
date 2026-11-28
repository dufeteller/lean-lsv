import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.IntervalCases

open Set
open scoped ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- A scalar C3 map on an open set has one common derivative budget on
each compact subset. These are genuine derivatives within that open set. -/
theorem scalar_compact_iteratedFDerivWithin_bound (g : ℝ → ℝ)
    (U S : Set ℝ) (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hg : ContDiffOn ℝ 3 g U) :
    ∃B : ℝ, 0 ≤ B ∧ ∀i : ℕ, i ≤ 3 → ∀y ∈ S,
      ‖iteratedFDerivWithin ℝ i g U y‖ ≤ B := by
  have hc (i : Fin 4) : ContinuousOn
      (fun y => ‖iteratedFDerivWithin ℝ (i:ℕ) g U y‖) S :=
    (hg.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt) hU.uniqueDiffOn).norm.mono hSU
  choose B hB using (fun i : Fin 4 => hS.bddAbove_image (hc i))
  let K := ∑i : Fin 4, max (B i) 0
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨K,hK,?_⟩
  intro i hi y hy
  let j : Fin 4 := ⟨i,by omega⟩
  exact (hB j (mem_image_of_mem _ hy)).trans
    ((le_max_left (B j) 0).trans
      (Finset.single_le_sum (fun k _ => le_max_right (B k) 0) (Finset.mem_univ j)))

/-- Composition with a fixed smooth scalar operation is uniformly C3
when the inner field stays in a compact subset of its smoothness region.
This applies to inverse, square root and logarithm away from zero. -/
theorem scalar_compact_C3_composition_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ) (U S : Set ℝ) (hU : IsOpen U) (hS : IsCompact S)
    (hSU : S ⊆ U) (hg : ContDiffOn ℝ 3 g U) :
    ∃B : ℝ, 0 ≤ B ∧ ∀(f : E → ℝ), ContDiff ℝ 3 f → Set.range f ⊆ S →
      ∀K : ℝ, 0 ≤ K →
      (∀i : ℕ, i ≤ 3 → ∀x, ‖iteratedFDeriv ℝ i f x‖ ≤ K) →
      ContDiff ℝ 3 (g ∘ f) ∧ ∀i : ℕ, i ≤ 3 → ∀x,
        ‖iteratedFDeriv ℝ i (g ∘ f) x‖ ≤ B*(K+1)^3 := by
  obtain ⟨C,hC,hc⟩ := scalar_compact_iteratedFDerivWithin_bound g U S hU hS hSU hg
  refine ⟨6*C,by positivity,?_⟩
  intro f hf hfs K hK hk
  have hfU : Set.range f ⊆ U := hfs.trans hSU
  have hreg : ContDiff ℝ 3 (g ∘ f) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hg.contDiffAt (hU.mem_nhds (hfU (mem_range_self x)))).comp x hf.contDiffAt
  refine ⟨hreg,?_⟩
  intro i hi x
  have hh := norm_iteratedFDeriv_comp_le' hfU hU.uniqueDiffOn hg hf
    (by exact_mod_cast hi) x
    (fun j hj => hc j (hj.trans hi) (f x) (hfs (mem_range_self x)))
    (D:=K+1) (fun j hj hj' => (hk j (hj'.trans hi) x).trans
      ((by linarith : K ≤ K+1).trans (le_self_pow₀ (by linarith : 1 ≤ K+1) (by omega))))
  have hfac : (i.factorial:ℝ) ≤ 6 := by interval_cases i <;> norm_num [Nat.factorial]
  have hpow : (K+1)^i ≤ (K+1)^3 := pow_le_pow_right₀ (by linarith) hi
  exact hh.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hfac hC) hpow (by positivity) (by positivity))

end
end LSV
