import LSV.UniformStepBrownianEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

theorem integral_interval_cutoff_const (a b u c : ℝ) (hab : a≤b) :
    (∫ s in Ioc a b,if s≤u then c else 0)=c*(min b u-min a u) := by
  change (∫ s in Ioc a b,(Iic u).indicator (fun _ => c) s)=_
  rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic]
  by_cases hua : u≤a
  · have he : Ioc a (min b u)=∅ := Ioc_eq_empty_of_le ((min_le_right b u).trans hua)
    rw [he]
    simp only [Measure.restrict_empty,integral_zero_measure,min_eq_right hua,
      min_eq_right (hua.trans hab),sub_self,mul_zero]
  · have hau := le_of_not_ge hua
    simp only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
      Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (le_min hab hau)),
      min_eq_left hau,mul_comm]

namespace OriginalLSVCoefficientValues

/-- Exact energy up to an arbitrary time, including the partial last cell. -/
theorem uniformStepField_prefix_energy_identity (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (H : ℕ → Ω → ℝ) (C : ℝ)
    (hb : ∀ k ω,|H k ω|≤C) (ω : Ω) (t : Icc (0:ℝ) d.T) :
    (∑ k∈Finset.range (n+1),(H k ω)^2*
      (min (d.scalarNormalizationGrid hT.le n (k+1)).1 t.1-
        min (d.scalarNormalizationGrid hT.le n k).1 t.1))=
      ∫ s in Ioc 0 t.1,(d.uniformStepField n H s ω)^2 := by
  let h := d.scalarEulerMesh n
  have hh : 0<h := d.scalarEulerMesh_pos hT n
  let f := fun s : ℝ => if s≤t.1 then (d.uniformStepField n H s ω)^2 else 0
  have hm : Measurable (fun s : ℝ => (d.uniformStepField n H s ω)^2) := by
    have hk : Measurable (fun s : ℝ => d.scalarNormalizationCellIndex n s) :=
      (measurable_id.div_const h).nat_floor
    exact ((measurable_of_countable (fun k => H k ω)).comp hk).pow_const 2
  have hfm : Measurable f := hm.ite measurableSet_Iic measurable_const
  have hfb (s : ℝ) : |f s|≤C^2 := by
    dsimp [f]
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs,uniformStepField] using
        pow_le_pow_left₀ (abs_nonneg _) (hb (d.scalarNormalizationCellIndex n s) ω) 2
    · simpa using sq_nonneg C
  have he := scalar_cell_integrals_sum f hfm (C^2) hfb h hh (n+1)
  rw [d.scalarEulerMesh_covers] at he
  have he' : (∫ s in Ioc 0 d.T,f s)=∫ s in Ioc 0 t.1,(d.uniformStepField n H s ω)^2 := by
    change (∫ s in Ioc 0 d.T,(Iic t.1).indicator (fun s => (d.uniformStepField n H s ω)^2) s)=_
    rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,min_eq_right t.2.2]
  rw [← he',← he]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [d.scalarNormalizationGrid_value hT n k hk'.le,
    d.scalarNormalizationGrid_value hT n (k+1) (Nat.succ_le_of_lt hk'),Nat.cast_add,Nat.cast_one]
  rw [← integral_interval_cutoff_const ((k:ℝ)*h) (((k:ℝ)+1)*h) t.1 ((H k ω)^2)
    (by nlinarith)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne (((k:ℝ)+1)*h))] with s hs hne
  have hc := d.scalarNormalizationCellIndex_refined_cell hT n 1 k (by norm_num) s
    (by simpa only [Nat.mul_one,Nat.add_sub_cancel] using
      (show s∈Ico ((k:ℝ)*h) (((k:ℝ)+1)*h) from ⟨hs.1.le,hs.2.lt_of_ne hne⟩))
  simp only [Nat.div_one] at hc
  simp only [f,uniformStepField,hc]

/-- Full elementary Itô isometry at every time. This is the time-local
estimate needed for the later Gronwall uniqueness argument. -/
theorem uniformStepProcess_isometry (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (n : ℕ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H k))
    (C : ℝ) (hC : 0≤C) (hb : ∀ k ω,|H k ω|≤C) (t : Icc (0:ℝ) d.T) :
    (∫ ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) H (n+1) t ω)^2 ∂μ)=
      ∫ ω,(∫ s in Ioc 0 t.1,(d.uniformStepField n H s ω)^2) ∂μ := by
  let τ := d.scalarNormalizationGrid hT.le n
  let V := fun u => W (min u t)
  let A := fun (u : Icc (0:ℝ) d.T) (_ : Ω) => (min u t).1
  have hV := martingale_deterministic_stop μ ℱ W hW t
  have hVQ : Martingale (fun u ω => (V u ω)^2-A u ω) ℱ μ :=
    martingale_deterministic_stop μ ℱ _ hQ t
  have he := elementaryMartingaleIntegral_isometry μ ℱ V A hV hVQ
    (fun u => hW2 _) τ (d.scalarNormalizationGrid_monotone hT n) H (n+1)
    (fun k _ => hH k) C hC (fun k _ => hb k)
  have hp (ω : Ω) : elementaryMartingaleProcess W τ H (n+1) t ω=
      elementaryMartingaleIntegral V τ H (n+1) ω := by
    simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,
      elementaryMartingaleIntegral,V,min_comm]
  change (∫ ω,(elementaryMartingaleProcess W τ H (n+1) t ω)^2 ∂μ)=_
  simp_rw [hp]
  rw [he]
  have hi (k : ℕ) : Integrable (fun ω => (H k ω)^2) μ := by
    apply (integrable_const (C^2)).mono'
      (((hH k).mono (ℱ.le _)).aestronglyMeasurable.pow 2)
    exact ae_of_all _ (fun ω => by
      change ‖(H k ω)^2‖≤C^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb k ω) 2)
  dsimp only [A]
  rw [← integral_finsetSum _ (fun k _ => (hi k).mul_const _)]
  apply integral_congr_ae
  exact ae_of_all _ (fun ω => d.uniformStepField_prefix_energy_identity hT n H C hb ω t)

end OriginalLSVCoefficientValues
end
end LSV
