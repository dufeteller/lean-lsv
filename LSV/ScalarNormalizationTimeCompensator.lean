import LSV.ScalarNormalizedMartingaleLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

theorem stopped_interval_integral (f : ℝ → ℝ) (s u t : ℝ) (hsu : s≤u) :
    (∫ r in Ioc (min t s) (min t u), f r)=
      ∫ r in Ioc s u, (Iic t).indicator f r := by
  rw [setIntegral_indicator measurableSet_Iic]
  by_cases hts : t≤s
  · rw [min_eq_left hts,min_eq_left (hts.trans hsu),Ioc_self,setIntegral_empty]
    have he : Ioc s u ∩ Iic t=∅ := by
      ext r
      simp only [mem_inter_iff,mem_Ioc,mem_Iic,mem_empty_iff_false,iff_false]
      rintro ⟨⟨hs,hu⟩,ht⟩
      linarith
    rw [he,setIntegral_empty]
  · have hst := le_of_not_ge hts
    rw [min_eq_right hst]
    have he : Ioc s (min t u)=Ioc s u ∩ Iic t := by
      ext r
      simp only [mem_Ioc,mem_inter_iff,mem_Iic,le_min_iff]
      tauto
    rw [he]

namespace OriginalLSVCoefficientValues

def scalarNormalizationEnergyDensity (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (d.scalarNormalizationStepField hT n s z)^2*
    extendedFactorDiffusion d.T d.amin d.a (s,z (scalarTimeClamp d.T hT s))

theorem scalarNormalizationEnergyDensity_measurable (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) :
    Measurable (fun p : ℝ × C(Icc (0:ℝ) d.T,ℝ) => d.scalarNormalizationEnergyDensity hT n p.1 p.2) := by
  apply ((d.scalarNormalizationStepField_measurable hT n).pow_const 2).mul
  exact (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable).comp
    (measurable_fst.prodMk (by fun_prop))

theorem scalarNormalizationEnergyDensity_bounds (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (n : ℕ) (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    0≤d.scalarNormalizationEnergyDensity hT n s z ∧
      d.scalarNormalizationEnergyDensity hT n s z≤d.amin⁻¹*d.amax := by
  have ha := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
    (s,z (scalarTimeClamp d.T hT s))
  have hs := pow_le_pow_left₀ (abs_nonneg _) (d.scalarNormalizationStepField_bound hT n s z) 2
  rw [sq_abs,inv_pow,Real.sq_sqrt d.amin_pos.le] at hs
  exact ⟨mul_nonneg (sq_nonneg _) (d.amin_pos.le.trans ha.1),
    mul_le_mul hs ha.2 (d.amin_pos.le.trans ha.1) (inv_nonneg.mpr d.amin_pos.le)⟩

def scalarNormalizationTimeCompensator (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ :=
  elementaryIntegralCompensator (d.scalarPathBracket hT) (d.scalarNormalizationGrid hT n)
    (d.scalarNormalizationStep (d.scalarNormalizationGrid hT n)) (n+1)

/-- The compensator of the continuous elementary integral is its bracket
energy up to the actual time, including the final partial cell. -/
theorem scalarNormalizationTimeCompensator_integral (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (n : ℕ) (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarNormalizationTimeCompensator hT.le n t z=
      ∫ s in Ioc 0 t.1, d.scalarNormalizationEnergyDensity hT.le n s z := by
  let h := d.scalarEulerMesh n
  let f := (Iic t.1).indicator (fun s => d.scalarNormalizationEnergyDensity hT.le n s z)
  have hf : Measurable f := ((d.scalarNormalizationEnergyDensity_measurable hT.le n).comp
    (measurable_id.prodMk measurable_const)).indicator measurableSet_Iic
  have hbound (s : ℝ) : |f s|≤d.amin⁻¹*d.amax := by
    by_cases hs : s∈Iic t.1
    · dsimp only [f]
      rw [indicator_of_mem hs,abs_of_nonneg (d.scalarNormalizationEnergyDensity_bounds hT.le n s z).1]
      exact (d.scalarNormalizationEnergyDensity_bounds hT.le n s z).2
    · dsimp only [f]
      rw [indicator_of_notMem hs,abs_zero]
      exact mul_nonneg (inv_nonneg.mpr d.amin_pos.le) (d.amin_pos.le.trans d.amin_le_amax)
  have hsum := scalar_cell_integrals_sum f hf (d.amin⁻¹*d.amax) hbound h
    (d.scalarEulerMesh_pos hT n) (n+1)
  rw [d.scalarEulerMesh_covers] at hsum
  have he : Ioc 0 d.T ∩ Iic t.1=Ioc 0 t.1 := by
    ext r
    simp only [mem_inter_iff,mem_Ioc,mem_Iic]
    constructor
    · rintro ⟨⟨h0,hT⟩,ht⟩; exact ⟨h0,ht⟩
    · rintro ⟨h0,ht⟩; exact ⟨⟨h0,ht.trans t.2.2⟩,ht⟩
  have htotal : (∫ s in Ioc 0 d.T, f s)=∫ s in Ioc 0 t.1,d.scalarNormalizationEnergyDensity hT.le n s z := by
    dsimp only [f]
    rw [setIntegral_indicator measurableSet_Iic,he]
  rw [← htotal,← hsum]
  unfold scalarNormalizationTimeCompensator elementaryIntegralCompensator
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [d.scalarPathBracket_increment hT.le _ _
    (min_le_min le_rfl (d.scalarNormalizationGrid_monotone hT n (Nat.le_succ j)))]
  change _*(∫ r in Ioc (min t.1 (d.scalarNormalizationGrid hT.le n j).1)
    (min t.1 (d.scalarNormalizationGrid hT.le n (j+1)).1), _) = _
  rw [stopped_interval_integral _ _ _ _ (d.scalarNormalizationGrid_monotone hT n (Nat.le_succ j)),
    d.scalarNormalizationGrid_value hT n j hj'.le,
    d.scalarNormalizationGrid_value hT n (j+1) (Nat.succ_le_of_lt hj'),
    Nat.cast_add,Nat.cast_one,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne (((j:ℝ)+1)*h))] with r hr hne
  have hr' : r∈Ico ((j:ℝ)*h) (((j:ℝ)+1)*h) := ⟨hr.1.le,hr.2.lt_of_ne hne⟩
  have hfield : d.scalarNormalizationStepField hT.le n r z=
      d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le n) j z := by
    have hh := d.scalarNormalizationStepField_refined_cell hT n 1 j (by omega) r
    simpa only [Nat.mul_one,Nat.add_sub_cancel,Nat.div_one] using
      hh (by simpa only [Nat.mul_one,Nat.add_sub_cancel] using hr') z
  by_cases ht : r∈Iic t.1
  · simp only [f,indicator_of_mem ht,scalarNormalizationEnergyDensity,hfield]
  · simp only [f,indicator_of_notMem ht,mul_zero]

end OriginalLSVCoefficientValues
end
end LSV
