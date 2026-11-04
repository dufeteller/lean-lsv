import LSV.LocalizedVariableBracketRepresentatives

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Cutting an integrable time density gives the exact stopped increment of
its primitive, including a partial final cell. -/
theorem bracketDensityPrimitive_cut_increment
    (d : OriginalLSVCoefficientValues) {Ω : Type*} (θ : ℝ→Ω→ℝ) (ω : Ω)
    (hθ : IntegrableOn (θ · ω) (Ioc 0 d.T)) (a b t : Icc (0:ℝ) d.T) (hab:a≤b) :
    d.bracketDensityPrimitive θ (min b t) ω-d.bracketDensityPrimitive θ (min a t) ω=
      ∫s in Ioc a.1 b.1,if s≤t.1 then θ s ω else 0 := by
  rw [d.bracketDensityPrimitive_increment θ ω hθ _ _ (min_le_min_right t hab)]
  change _=∫s in Ioc a.1 b.1,(Iic t.1).indicator (θ · ω) s
  rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic]
  change (∫s in Ioc (min a.1 t.1) (min b.1 t.1),θ s ω)=_
  by_cases hta:t≤a
  · rw [min_eq_right (show t.1≤a.1 from hta),min_eq_right (show t.1≤b.1 from hta.trans hab)]
    rw [Ioc_self,Ioc_eq_empty_of_le (show t.1≤a.1 from hta)]
  · rw [min_eq_left (show a.1≤t.1 from le_of_not_ge hta)]

/-- Exact weighted energy up to every time; the bracket density need only
be integrable along the path. -/
theorem uniformStepField_prefix_variableBracket_energy
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) {Ω : Type*}
    (θ : ℝ→Ω→ℝ) (ω : Ω) (hθ : IntegrableOn (θ · ω) (Ioc 0 d.T))
    (n : ℕ) (H : ℕ→Ω→ℝ) (C : ℝ) (hb : ∀k ω,|H k ω|≤C)
    (t : Icc (0:ℝ) d.T) :
    elementaryIntegralCompensator (d.bracketDensityPrimitive θ)
      (d.scalarNormalizationGrid hT.le n) H (n+1) t ω=
      ∫s in Ioc 0 t.1,(d.uniformStepField n H s ω)^2*θ s ω := by
  let h:=d.scalarEulerMesh n
  have hh:0<h:=d.scalarEulerMesh_pos hT n
  let f:=fun s:ℝ=>if s≤t.1 then (d.uniformStepField n H s ω)^2*θ s ω else 0
  have hm : Measurable (fun s:ℝ=>(d.uniformStepField n H s ω)^2):=
    ((measurable_of_countable (fun k=>H k ω)).comp ((measurable_id.div_const h).nat_floor)).pow_const 2
  have hi : IntegrableOn (fun s=>(d.uniformStepField n H s ω)^2*θ s ω) (Ioc 0 d.T):=by
    apply hθ.bdd_mul hm.aestronglyMeasurable
    exact ae_of_all _ (fun s=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs,uniformStepField] using pow_le_pow_left₀ (abs_nonneg _) (hb _ ω) 2)
  have hfi : IntegrableOn f (Ioc 0 d.T):=hi.indicator measurableSet_Iic
  have he:=scalar_cell_integrals_sum_of_integrable f h hh (n+1) (by
    change IntegrableOn f (Ioc 0 ((n+1:ℕ)*d.scalarEulerMesh n))
    rw [d.scalarEulerMesh_covers]; exact hfi)
  dsimp only [h] at he
  rw [d.scalarEulerMesh_covers] at he
  have he' : (∫s in Ioc 0 d.T,f s)=∫s in Ioc 0 t.1,(d.uniformStepField n H s ω)^2*θ s ω := by
    change (∫s in Ioc 0 d.T,(Iic t.1).indicator (fun s=>(d.uniformStepField n H s ω)^2*θ s ω) s)=_
    rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,min_eq_right t.2.2]
  rw [←he',←he]
  unfold elementaryIntegralCompensator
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
