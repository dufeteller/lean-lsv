import LSV.ScalarNormalizationGridRefinement
import LSV.ElementaryIntegralRefinement

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A general elementary field on the uniform grids. Only T from d enters
this definition; the coefficients H need not be the LSV normalizations. -/
def uniformStepField (d : OriginalLSVCoefficientValues) {Ω : Type*}
    (n : ℕ) (H : ℕ → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  H (d.scalarNormalizationCellIndex n s) ω

theorem uniformStepField_measurable (d : OriginalLSVCoefficientValues)
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k,Measurable (H k)) :
    Measurable (fun p : ℝ × Ω => d.uniformStepField n H p.1 p.2) := by
  have hg : Measurable (fun p : ℕ × Ω => H p.1 p.2) := measurable_from_prod_countable_right hH
  have hk : Measurable (fun p : ℝ × Ω => d.scalarNormalizationCellIndex n p.1) :=
    (measurable_fst.div_const (d.scalarEulerMesh n)).nat_floor
  exact hg.comp (hk.prodMk measurable_snd)

/-- Pathwise identification of the full elementary time energy. The use of
Ioc instead of Ico affects only finitely many Lebesgue-null endpoints. -/
theorem uniformStepField_energy_identity (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} (n : ℕ) (H : ℕ → Ω → ℝ) (C : ℝ) (hC : 0≤C)
    (hb : ∀ k ω,|H k ω|≤C) (ω : Ω) :
    (∑ k∈Finset.range (n+1),(H k ω)^2*
      ((d.scalarNormalizationGrid hT.le n (k+1)).1-(d.scalarNormalizationGrid hT.le n k).1))=
      ∫ s in Ioc 0 d.T,(d.uniformStepField n H s ω)^2 := by
  let h := d.scalarEulerMesh n
  have hh : 0<h := d.scalarEulerMesh_pos hT n
  have hm : Measurable (fun s : ℝ => (d.uniformStepField n H s ω)^2) := by
    have hk : Measurable (fun s : ℝ => d.scalarNormalizationCellIndex n s) :=
      (measurable_id.div_const h).nat_floor
    exact ((measurable_of_countable (fun k => H k ω)).comp hk).pow_const 2
  have hb' (s : ℝ) : |(d.uniformStepField n H s ω)^2|≤C^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs,uniformStepField] using pow_le_pow_left₀ (abs_nonneg _) (hb (d.scalarNormalizationCellIndex n s) ω) 2
  have he := scalar_cell_integrals_sum (fun s => (d.uniformStepField n H s ω)^2)
    hm (C^2) hb' h hh (n+1)
  rw [d.scalarEulerMesh_covers] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [d.scalarNormalizationGrid_cell hT n k hk']
  calc
    (H k ω)^2*h = ∫ s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),(H k ω)^2 := by
      have hlen : ((k:ℝ)+1)*h-(k:ℝ)*h=h := by ring
      simp only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
        Real.volume_Ioc,hlen,ENNReal.toReal_ofReal hh.le,mul_comm]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (volume.ae_ne (((k:ℝ)+1)*h))] with s hs hne
      have hc := d.scalarNormalizationCellIndex_refined_cell hT n 1 k (by norm_num) s
        (by simpa only [Nat.mul_one,Nat.add_sub_cancel] using
          (show s∈Ico ((k:ℝ)*h) (((k:ℝ)+1)*h) from ⟨hs.1.le,hs.2.lt_of_ne hne⟩))
      simp only [Nat.div_one] at hc
      simp only [uniformStepField,hc]

/-- Mean-square elementary Itô estimate, valid at EVERY time, for any
bounded predictable coefficients. Its right side is actual time energy. -/
theorem uniformStepProcess_L2_bound (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (n : ℕ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H k))
    (C : ℝ) (hC : 0≤C) (hb : ∀ k ω,|H k ω|≤C) (t : Icc (0:ℝ) d.T) :
    (∫ ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) H (n+1) t ω)^2 ∂μ)≤
      ∫ ω,(∫ s in Ioc 0 d.T,(d.uniformStepField n H s ω)^2) ∂μ := by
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
  change (∫ ω,(elementaryMartingaleProcess W τ H (n+1) t ω)^2 ∂μ)≤_
  simp_rw [hp]
  rw [he]
  have hi (k : ℕ) : Integrable (fun ω => (H k ω)^2) μ := by
    apply (integrable_const (C^2)).mono'
      (((hH k).mono (ℱ.le _)).aestronglyMeasurable.pow 2)
    exact ae_of_all _ (fun ω => by
      change ‖(H k ω)^2‖≤C^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb k ω) 2)
  calc
    _ ≤ ∑ k∈Finset.range (n+1),∫ ω,(H k ω)^2*((τ (k+1)).1-(τ k).1) ∂μ := by
      apply Finset.sum_le_sum
      intro k hk
      dsimp only [A]
      apply integral_mono ((hi k).mul_const _) ((hi k).mul_const _)
      intro ω
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      change min (τ (k+1)).1 t.1-min (τ k).1 t.1≤(τ (k+1)).1-(τ k).1
      have hτ : (τ k).1≤(τ (k+1)).1 := d.scalarNormalizationGrid_monotone hT n (Nat.le_succ k)
      rcases le_total t.1 (τ k).1 with ht|ht
      · rw [min_eq_right (ht.trans hτ),min_eq_right ht]; linarith
      · rw [min_eq_left ht]
        exact sub_le_sub_right (min_le_left _ _) _
    _ = _ := by
      rw [← integral_finsetSum _ (fun k _ => (hi k).mul_const _)]
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => d.uniformStepField_energy_identity hT n H C hC hb ω)

end OriginalLSVCoefficientValues
end
end LSV
