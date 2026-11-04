import LSV.ScalarNormalizationCrossEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The discrete error energy on a common refinement is exactly the time
integral of the difference of the actual normalization step fields. -/
theorem scalarNormalization_partition_energy (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n m : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    let l := (n+1)*(m+1)-1
    let τ := d.scalarNormalizationGrid hT.le l
    (∑ j∈Finset.range ((n+1)*(m+1)),
      (d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le n) (j/(m+1)) z-
        d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le m) (j/(n+1)) z)^2*
        (d.scalarPathBracket hT.le (τ (j+1)) z-d.scalarPathBracket hT.le (τ j) z))=
      ∫ t in Ioc 0 d.T,d.scalarNormalizationCrossEnergy hT.le n m t z := by
  dsimp only
  let l := (n+1)*(m+1)-1
  let h := d.scalarEulerMesh l
  have hh : 0<h := d.scalarEulerMesh_pos hT l
  have hl : l+1=(n+1)*(m+1) := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have hc : (((n+1)*(m+1):ℕ):ℝ)*h=d.T := by
    simpa only [hl] using d.scalarEulerMesh_covers l
  have hpair : Measurable (fun t : ℝ => (t,z)) := measurable_id.prodMk measurable_const
  have hfn : Measurable (fun t => d.scalarNormalizationCrossEnergy hT.le n m t z) := by
    simpa only [Function.comp_def] using (d.scalarNormalizationCrossEnergy_measurable hT.le n m).comp hpair
  have hb (t : ℝ) : |d.scalarNormalizationCrossEnergy hT.le n m t z|≤16*d.amin⁻¹*d.amax := by
    rw [abs_of_nonneg (d.scalarNormalizationCrossEnergy_bounds hT.le n m t z).1]
    exact (d.scalarNormalizationCrossEnergy_bounds hT.le n m t z).2
  have hsum := scalar_cell_integrals_sum (fun t => d.scalarNormalizationCrossEnergy hT.le n m t z)
    hfn (16*d.amin⁻¹*d.amax) hb h hh ((n+1)*(m+1))
  rw [hc] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j<l+1 := by simpa only [hl] using Finset.mem_range.mp hj
  rw [d.scalarPathBracket_increment hT.le _ _ (d.scalarNormalizationGrid_monotone hT l (Nat.le_succ j)),
    d.scalarNormalizationGrid_value hT l j hj'.le,
    d.scalarNormalizationGrid_value hT l (j+1) (Nat.succ_le_of_lt hj'),Nat.cast_add,Nat.cast_one,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne (((j:ℝ)+1)*h))] with r hr hne
  have hr' : r∈Ico ((j:ℝ)*h) (((j:ℝ)+1)*h) := ⟨hr.1.le,hr.2.lt_of_ne hne⟩
  have hn := d.scalarNormalizationStepField_refined_cell hT n (m+1) j (Nat.succ_pos _) r hr' z
  have hm : d.scalarNormalizationStepField hT.le m r z=
      d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le m) (j/(n+1)) z := by
    apply d.scalarNormalizationStepField_refined_cell hT m (n+1) j (Nat.succ_pos _)
    simpa only [Nat.mul_comm (m+1)] using hr'
  simp only [scalarNormalizationCrossEnergy,hn,hm]

end OriginalLSVCoefficientValues
end
end LSV
