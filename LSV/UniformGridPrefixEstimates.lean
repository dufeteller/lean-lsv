import LSV.UniformStepTimeIntegral
import LSV.ScalarSDEPathFields
import LSV.ElementaryIntegralComposition

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- At a grid time only preceding increments contribute, regardless of
the number of cells used to define the interpolated process. -/
theorem elementaryMartingaleProcess_grid_prefix {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H : ℕ → Ω → ℝ) (N j : ℕ) (hj : j≤N) (ω : Ω) :
    elementaryMartingaleProcess M τ H N (τ j) ω=elementaryMartingaleIntegral M τ H j ω := by
  induction j with
  | zero =>
    simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,
      min_eq_left (hτ (Nat.zero_le _)),sub_self,mul_zero,Finset.sum_const_zero,
      elementaryMartingaleIntegral,Finset.sum_range_zero]
  | succ j ih =>
    have he := elementaryMartingaleProcess_grid_increment M τ hτ H N j (by omega) ω
    have hi := ih (by omega)
    simp only [elementaryMartingaleIntegral,Finset.sum_range_succ] at hi ⊢
    linarith

/-- Subtraction of the coefficient fields commutes with the elementary integral. -/
theorem elementaryMartingaleProcess_sub_coeff {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (H G : ℕ → Ω → ℝ) (N : ℕ) (t : ι) (ω : Ω) :
    elementaryMartingaleProcess M τ H N t ω-elementaryMartingaleProcess M τ G N t ω=
      elementaryMartingaleProcess M τ (fun k ω => H k ω-G k ω) N t ω := by
  simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,← Finset.sum_sub_distrib,sub_mul]

namespace OriginalLSVCoefficientValues

/-- Exact grid-prefix Itô energy; the sum ends strictly before j. -/
theorem uniformStepProcess_grid_energy (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ) (hW2 : ∀ t,MemLp (W t) 2 μ)
    (n : ℕ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H k))
    (C : ℝ) (hC : 0≤C) (hb : ∀ k ω,|H k ω|≤C) (j : ℕ) (hj : j≤n+1) :
    (∫ ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) H (n+1)
      (d.scalarNormalizationGrid hT.le n j) ω)^2 ∂μ)=
      d.scalarEulerMesh n*∑ k∈Finset.range j,∫ ω,(H k ω)^2 ∂μ := by
  simp_rw [elementaryMartingaleProcess_grid_prefix W _ (d.scalarNormalizationGrid_monotone hT n) H (n+1) j hj]
  rw [elementaryMartingaleIntegral_isometry μ ℱ W (fun t (_ : Ω) => t.1) hW hQ hW2 _
    (d.scalarNormalizationGrid_monotone hT n) H j (fun k _ => hH k) C hC (fun k _ => hb k),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [d.scalarNormalizationGrid_cell hT n k (lt_of_lt_of_le (Finset.mem_range.mp hk) hj),integral_mul_const]
  ring

/-- The deterministic clock integral on a grid prefix is the left sum. -/
theorem uniformStepProcess_clock_grid (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (H : ℕ → Ω → ℝ) (j : ℕ) (hj : j≤n+1) (ω : Ω) :
    elementaryMartingaleProcess (fun t (_ : Ω) => t.1) (d.scalarNormalizationGrid hT.le n)
      H (n+1) (d.scalarNormalizationGrid hT.le n j) ω=
      d.scalarEulerMesh n*∑ k∈Finset.range j,H k ω := by
  rw [elementaryMartingaleProcess_grid_prefix _ _ (d.scalarNormalizationGrid_monotone hT n) H (n+1) j hj]
  simp only [elementaryMartingaleIntegral,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [d.scalarNormalizationGrid_cell hT n k (lt_of_lt_of_le (Finset.mem_range.mp hk) hj)]
  ring

/-- The drift energy on the prefix has the same strict past sum as the
stochastic energy. This makes the subsequent discrete Gronwall non-circular. -/
theorem uniformStepProcess_clock_grid_square (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (H : ℕ → Ω → ℝ) (j : ℕ) (hj : j≤n+1) (ω : Ω) :
    (elementaryMartingaleProcess (fun t (_ : Ω) => t.1) (d.scalarNormalizationGrid hT.le n)
      H (n+1) (d.scalarNormalizationGrid hT.le n j) ω)^2≤
      d.T*d.scalarEulerMesh n*∑ k∈Finset.range j,(H k ω)^2 := by
  rw [d.uniformStepProcess_clock_grid hT n H j hj ω]
  have he := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range j) (fun k => H k ω) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at he
  have hm := mul_le_mul_of_nonneg_left he (sq_nonneg (d.scalarEulerMesh n))
  have hmesh : (j:ℝ)*d.scalarEulerMesh n≤d.T := by
    rw [← d.scalarEulerMesh_covers n]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (d.scalarEulerMesh_pos hT n).le
  have hp := mul_le_mul_of_nonneg_right hmesh
    (show 0≤d.scalarEulerMesh n*∑ k∈Finset.range j,(H k ω)^2 from
      mul_nonneg (d.scalarEulerMesh_pos hT n).le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  nlinarith

end OriginalLSVCoefficientValues
end
end LSV
