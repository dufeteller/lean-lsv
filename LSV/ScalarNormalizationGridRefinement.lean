import LSV.ScalarNormalizationEnergyLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem scalarNormalization_refined_mesh (d : OriginalLSVCoefficientValues)
    (n p : ℕ) (hp : 0<p) :
    (p:ℝ)*d.scalarEulerMesh ((n+1)*p-1)=d.scalarEulerMesh n := by
  have hprod : 1≤(n+1)*p := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) hp)
  simp only [scalarEulerMesh,Nat.sub_add_cancel hprod,Nat.cast_mul]
  field_simp

theorem scalarNormalizationGrid_refine (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n p : ℕ) (hp : 0<p) (k : ℕ) :
    d.scalarNormalizationGrid hT ((n+1)*p-1) (k*p)=d.scalarNormalizationGrid hT n k := by
  unfold scalarNormalizationGrid
  rw [Nat.cast_mul,mul_assoc,d.scalarNormalization_refined_mesh n p hp]

theorem scalarNormalizationCellIndex_refined_cell
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n p j : ℕ) (hp : 0<p) (t : ℝ)
    (ht : t∈Ico ((j:ℝ)*d.scalarEulerMesh ((n+1)*p-1))
      (((j:ℝ)+1)*d.scalarEulerMesh ((n+1)*p-1))) :
    d.scalarNormalizationCellIndex n t=j/p := by
  let h := d.scalarEulerMesh ((n+1)*p-1)
  have hh : 0<h := d.scalarEulerMesh_pos hT _
  have hcoarse := d.scalarNormalization_refined_mesh n p hp
  have ht0 : 0≤t := (mul_nonneg (Nat.cast_nonneg _) hh.le).trans ht.1
  apply (Nat.floor_eq_iff (div_nonneg ht0 (d.scalarEulerMesh_pos hT n).le)).mpr
  constructor
  · apply (le_div_iff₀ (d.scalarEulerMesh_pos hT n)).mpr
    rw [← hcoarse,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self j p) hh.le).trans ht.1
  · apply (div_lt_iff₀ (d.scalarEulerMesh_pos hT n)).mpr
    rw [← hcoarse,← mul_assoc]
    apply ht.2.trans_le
    apply mul_le_mul_of_nonneg_right _ hh.le
    have hn : j+1≤(j/p+1)*p := by
      simpa only [Nat.mul_comm p] using Nat.succ_le_of_lt (Nat.lt_mul_div_succ j hp)
    exact_mod_cast hn

/-- Both grid integrands have their declared coarse values on each cell
of a common refinement. Endpoints are handled through almost everywhere
equality when this identity is integrated. -/
theorem scalarNormalizationStepField_refined_cell
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n p j : ℕ) (hp : 0<p) (t : ℝ)
    (ht : t∈Ico ((j:ℝ)*d.scalarEulerMesh ((n+1)*p-1))
      (((j:ℝ)+1)*d.scalarEulerMesh ((n+1)*p-1)))
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarNormalizationStepField hT.le n t z=
      d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le n) (j/p) z := by
  unfold scalarNormalizationStepField
  rw [d.scalarNormalizationCellIndex_refined_cell hT n p j hp t ht]

end OriginalLSVCoefficientValues
end
end LSV
