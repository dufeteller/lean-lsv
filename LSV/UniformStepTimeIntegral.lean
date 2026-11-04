import LSV.UniformStepPrefixEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Time integral of a bounded step field, including the partial last cell. -/
theorem uniformStepField_prefix_integral_identity (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (H : ℕ → Ω → ℝ) (C : ℝ)
    (hC : 0≤C) (hb : ∀ k ω,|H k ω|≤C) (ω : Ω) (t : Icc (0:ℝ) d.T) :
    (∑ k∈Finset.range (n+1),H k ω*
      (min (d.scalarNormalizationGrid hT.le n (k+1)).1 t.1-
        min (d.scalarNormalizationGrid hT.le n k).1 t.1))=
      ∫ s in Ioc 0 t.1,d.uniformStepField n H s ω := by
  let h := d.scalarEulerMesh n
  have hh : 0<h := d.scalarEulerMesh_pos hT n
  let f := fun s : ℝ => if s≤t.1 then d.uniformStepField n H s ω else 0
  have hm : Measurable (fun s : ℝ => d.uniformStepField n H s ω) := by
    have hk : Measurable (fun s : ℝ => d.scalarNormalizationCellIndex n s) :=
      (measurable_id.div_const h).nat_floor
    exact (measurable_of_countable (fun k => H k ω)).comp hk
  have hfm : Measurable f := hm.ite measurableSet_Iic measurable_const
  have hfb (s : ℝ) : |f s|≤C := by
    dsimp [f]
    split_ifs
    · exact hb (d.scalarNormalizationCellIndex n s) ω
    · simpa using hC
  have he := scalar_cell_integrals_sum f hfm (C) hfb h hh (n+1)
  rw [d.scalarEulerMesh_covers] at he
  have he' : (∫ s in Ioc 0 d.T,f s)=∫ s in Ioc 0 t.1,d.uniformStepField n H s ω := by
    change (∫ s in Ioc 0 d.T,(Iic t.1).indicator (fun s => d.uniformStepField n H s ω) s)=_
    rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,min_eq_right t.2.2]
  rw [← he',← he]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [d.scalarNormalizationGrid_value hT n k hk'.le,
    d.scalarNormalizationGrid_value hT n (k+1) (Nat.succ_le_of_lt hk'),Nat.cast_add,Nat.cast_one]
  rw [← integral_interval_cutoff_const ((k:ℝ)*h) (((k:ℝ)+1)*h) t.1 (H k ω)
    (by nlinarith)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne (((k:ℝ)+1)*h))] with s hs hne
  have hc := d.scalarNormalizationCellIndex_refined_cell hT n 1 k (by norm_num) s
    (by simpa only [Nat.mul_one,Nat.add_sub_cancel] using
      (show s∈Ico ((k:ℝ)*h) (((k:ℝ)+1)*h) from ⟨hs.1.le,hs.2.lt_of_ne hne⟩))
  simp only [Nat.div_one] at hc
  simp only [f,uniformStepField,hc]

/-- The deterministic clock version of the elementary integral is the
Lebesgue integral of its step coefficients. -/
theorem uniformStepProcess_clock_identity (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (H : ℕ → Ω → ℝ) (C : ℝ) (hC : 0≤C)
    (hb : ∀ k ω,|H k ω|≤C) (ω : Ω) (t : Icc (0:ℝ) d.T) :
    elementaryMartingaleProcess (fun u (_ : Ω) => u.1)
      (d.scalarNormalizationGrid hT.le n) H (n+1) t ω=
      ∫ s in Ioc 0 t.1,d.uniformStepField n H s ω := by
  change (∑ k∈Finset.range (n+1),H k ω*
    (min t.1 (d.scalarNormalizationGrid hT.le n (k+1)).1-
      min t.1 (d.scalarNormalizationGrid hT.le n k).1))=_
  simpa only [min_comm] using
    d.uniformStepField_prefix_integral_identity hT n H C hC hb ω t

end OriginalLSVCoefficientValues
end
end LSV
