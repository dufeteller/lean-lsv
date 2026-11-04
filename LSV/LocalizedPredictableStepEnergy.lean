import LSV.LocalizedItoActualBracket

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Common-refinement time energy for arbitrary step fields, not just the
special normalization fields used in the scalar construction. -/
theorem uniformStepField_cross_partition_energy
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) {Ω : Type*}
    (n m : ℕ) (H G : ℕ → Ω → ℝ) (C D : ℝ)
    (hH : ∀k ω,|H k ω|≤C) (hG : ∀k ω,|G k ω|≤D) (ω : Ω) :
    let l:=(n+1)*(m+1)-1
    let τ:=d.scalarNormalizationGrid hT.le l
    (∑j∈Finset.range ((n+1)*(m+1)),(H (j/(m+1)) ω-G (j/(n+1)) ω)^2*
      ((τ (j+1)).1-(τ j).1))=
      ∫s in Ioc 0 d.T,(d.uniformStepField n H s ω-d.uniformStepField m G s ω)^2 := by
  dsimp only
  let l:=(n+1)*(m+1)-1
  let h:=d.scalarEulerMesh l
  have hh:0<h:=d.scalarEulerMesh_pos hT l
  have hl:l+1=(n+1)*(m+1):=Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have hc:(((n+1)*(m+1):ℕ):ℝ)*h=d.T:=by simpa only [hl] using d.scalarEulerMesh_covers l
  have hm (k : ℕ) (J : ℕ → Ω → ℝ) : Measurable (fun s=>d.uniformStepField k J s ω) := by
    exact (measurable_of_countable (fun j=>J j ω)).comp
      ((measurable_id.div_const (d.scalarEulerMesh k)).nat_floor)
  have hf:Measurable (fun s=>(d.uniformStepField n H s ω-d.uniformStepField m G s ω)^2):=
    ((hm n H).sub (hm m G)).pow_const 2
  have hb (s : ℝ) : |(d.uniformStepField n H s ω-d.uniformStepField m G s ω)^2|≤(C+D)^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h:=(abs_sub _ _).trans (add_le_add (hH (d.scalarNormalizationCellIndex n s) ω)
      (hG (d.scalarNormalizationCellIndex m s) ω))
    simpa only [sq_abs,uniformStepField] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsum:=scalar_cell_integrals_sum _ hf ((C+D)^2) hb h hh ((n+1)*(m+1))
  rw [hc] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j<l+1:=by simpa only [hl] using Finset.mem_range.mp hj
  rw [d.scalarNormalizationGrid_value hT l j hj'.le,
    d.scalarNormalizationGrid_value hT l (j+1) (Nat.succ_le_of_lt hj'),Nat.cast_add,Nat.cast_one]
  have hlen:((j:ℝ)+1)*h-(j:ℝ)*h=h:=by ring
  rw [hlen]
  have he : (H (j/(m+1)) ω-G (j/(n+1)) ω)^2*h=
      ∫s in Ioc ((j:ℝ)*h) (((j:ℝ)+1)*h),(H (j/(m+1)) ω-G (j/(n+1)) ω)^2 := by
    simp only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
      Real.volume_Ioc,hlen,ENNReal.toReal_ofReal hh.le,mul_comm]
  rw [he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne (((j:ℝ)+1)*h))] with s hs hne
  have hs':s∈Ico ((j:ℝ)*h) (((j:ℝ)+1)*h):=⟨hs.1.le,hs.2.lt_of_ne hne⟩
  have hn:=d.scalarNormalizationCellIndex_refined_cell hT n (m+1) j (Nat.succ_pos _) s hs'
  have hm:d.scalarNormalizationCellIndex m s=j/(n+1):=by
    apply d.scalarNormalizationCellIndex_refined_cell hT m (n+1) j (Nat.succ_pos _)
    simpa only [Nat.mul_comm (m+1)] using hs'
  simp only [uniformStepField,hn,hm]

/-- Terminal Itô difference isometry on two arbitrary uniform grids. The
common refinement and its energy are derived explicitly. -/
theorem uniformStepTerminal_cross_isometry
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (n m : ℕ) (H G : ℕ → Ω → ℝ)
    (hHa : ∀k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H k))
    (hGa : ∀k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le m k)] (G k))
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hH : ∀k ω,|H k ω|≤C) (hG : ∀k ω,|G k ω|≤D) :
    (∫ω,(elementaryMartingaleIntegral W (d.scalarNormalizationGrid hT.le n) H (n+1) ω-
      elementaryMartingaleIntegral W (d.scalarNormalizationGrid hT.le m) G (m+1) ω)^2 ∂μ)=
      ∫ω,(∫s in Ioc 0 d.T,(d.uniformStepField n H s ω-d.uniformStepField m G s ω)^2) ∂μ := by
  let l:=(n+1)*(m+1)-1
  let τ:=d.scalarNormalizationGrid hT.le l
  have hgN (k : ℕ) : τ (k*(m+1))=d.scalarNormalizationGrid hT.le n k:=
    d.scalarNormalizationGrid_refine hT.le n (m+1) (Nat.succ_pos _) k
  have hgM (k : ℕ) : τ (k*(n+1))=d.scalarNormalizationGrid hT.le m k:=by
    have he:l=(m+1)*(n+1)-1:=by dsimp [l]; rw [Nat.mul_comm]
    dsimp [τ]; rw [he]
    exact d.scalarNormalizationGrid_refine hT.le m (n+1) (Nat.succ_pos _) k
  have hH' (k : ℕ) : StronglyMeasurable[ℱ (τ (k*(m+1)))] (H k):=by rw [hgN]; exact hHa k
  have hG' (k : ℕ) : StronglyMeasurable[ℱ (τ (k*(n+1)))] (G k):=by rw [hgM]; exact hGa k
  have hi:=elementaryMartingaleIntegral_refined_difference_isometry μ ℱ W (fun t _=>t.1)
    hW hQ hW2 τ (d.scalarNormalizationGrid_monotone hT l) H G (n+1) (m+1) (m+1) (n+1)
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.mul_comm _ _) hH' hG' C D hC hD hH hG
  simp_rw [hgN,hgM] at hi
  rw [hi]
  have hint (j : ℕ) : Integrable (fun ω=>(H (j/(m+1)) ω-G (j/(n+1)) ω)^2*
      ((τ (j+1)).1-(τ j).1)) μ := by
    have hm : AEStronglyMeasurable (fun ω=>(H (j/(m+1)) ω-G (j/(n+1)) ω)^2) μ:=
      (((hHa _).mono (ℱ.le _)).sub ((hGa _).mono (ℱ.le _))).aestronglyMeasurable.pow 2
    have hb (ω) : |(H (j/(m+1)) ω-G (j/(n+1)) ω)^2|≤(C+D)^2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs,uniformStepField] using pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hH _ ω) (hG _ ω))) 2
    exact ((integrable_const ((C+D)^2)).mono' hm (ae_of_all _ hb)).mul_const _
  rw [← integral_finsetSum _ (fun j _=>hint j)]
  exact integral_congr_ae (ae_of_all _ (fun ω=>d.uniformStepField_cross_partition_energy hT n m H G C D hH hG ω))

end OriginalLSVCoefficientValues
end
end LSV
