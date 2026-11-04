import LSV.LocalizedVariableBracketPrefix
import LSV.LocalizedElementaryCrossCompensator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Exact weighted mixed compensator up to every time; the signed bracket density need only
be integrable along the path. -/
theorem uniformStepField_prefix_crossBracket_energy
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) {Ω : Type*}
    (θ : ℝ→Ω→ℝ) (ω : Ω) (hθ : IntegrableOn (θ · ω) (Ioc 0 d.T))
    (n : ℕ) (H K : ℕ→Ω→ℝ) (CH CK : ℝ) (hbH : ∀k ω,|H k ω|≤CH) (hbK : ∀k ω,|K k ω|≤CK)
    (t : Icc (0:ℝ) d.T) :
    elementaryIntegralCrossCompensator (d.bracketDensityPrimitive θ)
      (d.scalarNormalizationGrid hT.le n) H K (n+1) t ω=
      ∫s in Ioc 0 t.1,d.uniformStepField n H s ω*d.uniformStepField n K s ω*θ s ω := by
  let h:=d.scalarEulerMesh n
  have hh:0<h:=d.scalarEulerMesh_pos hT n
  let f:=fun s:ℝ=>if s≤t.1 then d.uniformStepField n H s ω*d.uniformStepField n K s ω*θ s ω else 0
  have hm : Measurable (fun s:ℝ=>d.uniformStepField n H s ω*d.uniformStepField n K s ω):=
    ((measurable_of_countable (fun k=>H k ω)).comp ((measurable_id.div_const h).nat_floor)).mul
      ((measurable_of_countable (fun k=>K k ω)).comp ((measurable_id.div_const h).nat_floor))
  have hi : IntegrableOn (fun s=>d.uniformStepField n H s ω*d.uniformStepField n K s ω*θ s ω) (Ioc 0 d.T):=by
    apply hθ.bdd_mul hm.aestronglyMeasurable
    refine ae_of_all _ (fun s=>?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hbH _ ω) (hbK _ ω) (abs_nonneg _) ((abs_nonneg _).trans (hbH 0 ω))
  have hfi : IntegrableOn f (Ioc 0 d.T):=hi.indicator measurableSet_Iic
  have he:=scalar_cell_integrals_sum_of_integrable f h hh (n+1) (by
    change IntegrableOn f (Ioc 0 ((n+1:ℕ)*d.scalarEulerMesh n))
    rw [d.scalarEulerMesh_covers]; exact hfi)
  dsimp only [h] at he
  rw [d.scalarEulerMesh_covers] at he
  have he' : (∫s in Ioc 0 d.T,f s)=∫s in Ioc 0 t.1,d.uniformStepField n H s ω*d.uniformStepField n K s ω*θ s ω := by
    change (∫s in Ioc 0 d.T,(Iic t.1).indicator (fun s=>d.uniformStepField n H s ω*d.uniformStepField n K s ω*θ s ω) s)=_
    rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,min_eq_right t.2.2]
  rw [←he',←he]
  unfold elementaryIntegralCrossCompensator
  apply Finset.sum_congr rfl
  intro k hk
  have hk':k<n+1:=Finset.mem_range.mp hk
  rw [min_comm t (d.scalarNormalizationGrid hT.le n (k+1)),
    min_comm t (d.scalarNormalizationGrid hT.le n k)]
  rw [d.bracketDensityPrimitive_cut_increment θ ω hθ _ _ t
    (d.scalarNormalizationGrid_monotone hT n (Nat.le_succ k)),
    d.scalarNormalizationGrid_value hT n k hk'.le,
    d.scalarNormalizationGrid_value hT n (k+1) (Nat.succ_le_of_lt hk'),Nat.cast_add,Nat.cast_one,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne (((k:ℝ)+1)*h))] with s hs hne
  have hc:=d.scalarNormalizationCellIndex_refined_cell hT n 1 k (by norm_num) s
    (by simpa only [Nat.mul_one,Nat.add_sub_cancel] using
      (show s∈Ico ((k:ℝ)*h) (((k:ℝ)+1)*h) from ⟨hs.1.le,hs.2.lt_of_ne hne⟩))
  simp only [Nat.div_one] at hc
  dsimp only [f,uniformStepField]
  rw [hc]
  split_ifs <;> simp

end OriginalLSVCoefficientValues
end
end LSV
