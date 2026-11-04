import LSV.LocalizedLocalEnergyCompensator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- The finite partition identity requires only integrability, not a bounded
time density. -/
theorem scalar_cell_integrals_sum_of_integrable
    (f : ℝ→ℝ) (h : ℝ) (hh : 0<h) (n : ℕ)
    (hf : IntegrableOn f (Ioc 0 ((n:ℝ)*h))) :
    (∑k∈Finset.range n,∫s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),f s)=
      ∫s in Ioc 0 ((n:ℝ)*h),f s := by
  have hcell (k : ℕ) : (k:ℝ)*h≤((k+1:ℕ):ℝ)*h:=by push_cast; nlinarith
  have hint (k : ℕ) (hk:k<n) : IntervalIntegrable f volume ((k:ℝ)*h) (((k+1:ℕ):ℝ)*h) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hcell k)).mpr
    apply hf.mono_set
    apply Ioc_subset_Ioc
    · positivity
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hh.le
  have he:=intervalIntegral.sum_integral_adjacent_intervals (a:=fun k:ℕ=>(k:ℝ)*h) (n:=n) hint
  simp_rw [intervalIntegral.integral_of_le (hcell _)] at he
  simp only [Nat.cast_zero,zero_mul] at he
  rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(n:ℝ)*h by positivity)] at he
  simpa using he

namespace OriginalLSVCoefficientValues

/-- The actual absolutely continuous quadratic compensator. No bound or
strict positivity of its time density is built into this definition. -/
def bracketDensityPrimitive (d : OriginalLSVCoefficientValues)
    {Ω : Type*} (θ : ℝ→Ω→ℝ) (t : Icc (0:ℝ) d.T) (ω : Ω) : ℝ :=
  ∫s in Ioc 0 t.1,θ s ω

theorem bracketDensityPrimitive_increment
    (d : OriginalLSVCoefficientValues) {Ω : Type*} (θ : ℝ→Ω→ℝ) (ω : Ω)
    (hθ : IntegrableOn (θ · ω) (Ioc 0 d.T)) (s t : Icc (0:ℝ) d.T) (hst:s≤t) :
    d.bracketDensityPrimitive θ t ω-d.bracketDensityPrimitive θ s ω=
      ∫u in Ioc s.1 t.1,θ u ω := by
  have hi0 : IntervalIntegrable (θ · ω) volume 0 s.1:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le s.2.1).mpr (hθ.mono_set (Ioc_subset_Ioc le_rfl s.2.2))
  have hist : IntervalIntegrable (θ · ω) volume s.1 t.1:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (hθ.mono_set (Ioc_subset_Ioc s.2.1 t.2.2))
  have he:=intervalIntegral.integral_add_adjacent_intervals hi0 hist
  rw [intervalIntegral.integral_of_le s.2.1,intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_of_le t.2.1] at he
  exact sub_eq_iff_eq_add.mpr (by simpa only [bracketDensityPrimitive,add_comm] using he.symm)

/-- Common-refinement energy with an arbitrary integrable random time density.
This is the exact analogue of the unit-bracket identity, with ∫H²dA replacing
∫H²dt and A defined as the genuine primitive of θ. -/
theorem uniformStepField_cross_partition_bracket_energy
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) {Ω : Type*}
    (θ : ℝ→Ω→ℝ) (ω : Ω) (hθ : IntegrableOn (θ · ω) (Ioc 0 d.T))
    (n m : ℕ) (H G : ℕ→Ω→ℝ) (C D : ℝ)
    (hH : ∀k ω,|H k ω|≤C) (hG : ∀k ω,|G k ω|≤D) :
    let l:=(n+1)*(m+1)-1
    let τ:=d.scalarNormalizationGrid hT.le l
    (∑j∈Finset.range ((n+1)*(m+1)),(H (j/(m+1)) ω-G (j/(n+1)) ω)^2*
      (d.bracketDensityPrimitive θ (τ (j+1)) ω-d.bracketDensityPrimitive θ (τ j) ω))=
      ∫s in Ioc 0 d.T,(d.uniformStepField n H s ω-d.uniformStepField m G s ω)^2*θ s ω := by
  dsimp only
  let l:=(n+1)*(m+1)-1
  let h:=d.scalarEulerMesh l
  have hh:0<h:=d.scalarEulerMesh_pos hT l
  have hl:l+1=(n+1)*(m+1):=Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have hc:(((n+1)*(m+1):ℕ):ℝ)*h=d.T:=by simpa only [hl] using d.scalarEulerMesh_covers l
  have hm (k : ℕ) (J : ℕ→Ω→ℝ) : Measurable (fun s=>d.uniformStepField k J s ω):=
    (measurable_of_countable (fun j=>J j ω)).comp ((measurable_id.div_const (d.scalarEulerMesh k)).nat_floor)
  have hf:Measurable (fun s=>(d.uniformStepField n H s ω-d.uniformStepField m G s ω)^2):=
    ((hm n H).sub (hm m G)).pow_const 2
  have hb (s : ℝ) : |(d.uniformStepField n H s ω-d.uniformStepField m G s ω)^2|≤(C+D)^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs,uniformStepField] using pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hH _ ω) (hG _ ω))) 2
  have hfi : IntegrableOn (fun s=>(d.uniformStepField n H s ω-d.uniformStepField m G s ω)^2*θ s ω)
      (Ioc 0 d.T):=hθ.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hb)
  have hsum:=scalar_cell_integrals_sum_of_integrable _ h hh ((n+1)*(m+1)) (by simpa only [hc] using hfi)
  rw [hc] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j<l+1:=by simpa only [hl] using Finset.mem_range.mp hj
  rw [d.bracketDensityPrimitive_increment θ ω hθ _ _ (d.scalarNormalizationGrid_monotone hT l (Nat.le_succ j)),
    d.scalarNormalizationGrid_value hT l j hj'.le,
    d.scalarNormalizationGrid_value hT l (j+1) (Nat.succ_le_of_lt hj'),Nat.cast_add,Nat.cast_one,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne (((j:ℝ)+1)*h))] with s hs hne
  have hs':s∈Ico ((j:ℝ)*h) (((j:ℝ)+1)*h):=⟨hs.1.le,hs.2.lt_of_ne hne⟩
  have hn:=d.scalarNormalizationCellIndex_refined_cell hT n (m+1) j (Nat.succ_pos _) s hs'
  have hm':d.scalarNormalizationCellIndex m s=j/(n+1):=by
    apply d.scalarNormalizationCellIndex_refined_cell hT m (n+1) j (Nat.succ_pos _)
    simpa only [Nat.mul_comm (m+1)] using hs'
  simp only [uniformStepField,hn,hm']

/-- Actual terminal Itô difference isometry for a driver whose quadratic
compensator is the integral of an integrable, possibly unbounded random density.
The same deterministic common refinement is used on both sides. -/
theorem uniformStepTerminal_cross_variableBracket_isometry
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (θ : ℝ→Ω→ℝ)
    (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (hθ : ∀ᵐω∂μ,IntegrableOn (θ · ω) (Ioc 0 d.T))
    (n m : ℕ) (H G : ℕ→Ω→ℝ)
    (hHa : ∀k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H k))
    (hGa : ∀k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le m k)] (G k))
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hH : ∀k ω,|H k ω|≤C) (hG : ∀k ω,|G k ω|≤D) :
    (∫ω,(elementaryMartingaleIntegral W (d.scalarNormalizationGrid hT.le n) H (n+1) ω-
      elementaryMartingaleIntegral W (d.scalarNormalizationGrid hT.le m) G (m+1) ω)^2 ∂μ)=
      ∫ω,(∫s in Ioc 0 d.T,(d.uniformStepField n H s ω-d.uniformStepField m G s ω)^2*θ s ω) ∂μ := by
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
  have hi:=elementaryMartingaleIntegral_refined_difference_isometry μ ℱ W (d.bracketDensityPrimitive θ)
    hW hQ hW2 τ (d.scalarNormalizationGrid_monotone hT l) H G (n+1) (m+1) (m+1) (n+1)
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.mul_comm _ _) hH' hG' C D hC hD hH hG
  simp_rw [hgN,hgM] at hi
  rw [hi]
  have hint (j : ℕ) : Integrable (fun ω=>(H (j/(m+1)) ω-G (j/(n+1)) ω)^2*
      (d.bracketDensityPrimitive θ (τ (j+1)) ω-d.bracketDensityPrimitive θ (τ j) ω)) μ := by
    have hm : AEStronglyMeasurable (fun ω=>(H (j/(m+1)) ω-G (j/(n+1)) ω)^2) μ:=
      (((hHa _).mono (ℱ.le _)).sub ((hGa _).mono (ℱ.le _))).aestronglyMeasurable.pow 2
    have hb (ω) : |(H (j/(m+1)) ω-G (j/(n+1)) ω)^2|≤(C+D)^2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hH _ ω) (hG _ ω))) 2
    exact ((martingale_compensator_integrable μ ℱ W _ hW2 hQ (τ (j+1))).sub
      (martingale_compensator_integrable μ ℱ W _ hW2 hQ (τ j))).bdd_mul hm (ae_of_all _ hb)
  rw [← integral_finsetSum _ (fun j _=>hint j)]
  exact integral_congr_ae (hθ.mono (fun ω hω=>d.uniformStepField_cross_partition_bracket_energy hT θ ω hω n m H G C D hH hG))

end OriginalLSVCoefficientValues
end
end LSV
