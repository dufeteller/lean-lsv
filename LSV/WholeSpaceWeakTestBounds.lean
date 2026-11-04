import LSV.SmoothCompactTestBounds
import LSV.WeakEntropyLimit

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

theorem wholeSpace_temporal_test_bound (T : ℝ) (γ : ℝ→ℝ) (hγ : Continuous γ)
    (φ : ℝ×ℝ→ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ,0≤B ∧ ∀ᵐ w ∂(compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ)),
      |γ w.1*φ w.2|≤B := by
  obtain ⟨A,hA⟩:=isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn γ (Icc 0 T) from hγ.continuousOn)
  obtain ⟨C,hC⟩:=hφ.bounded_above_of_compact_support hc
  refine ⟨|A| * |C|,mul_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with w hw
  rw [abs_mul]
  apply mul_le_mul _ _ (abs_nonneg _) (abs_nonneg _)
  · exact (show |γ w.1|≤A by simpa only [Real.norm_eq_abs] using hA w.1 hw).trans (le_abs_self _)
  · exact (show |φ w.2|≤C by simpa only [Real.norm_eq_abs] using hC w.2).trans (le_abs_self _)

theorem wholeSpace_generator_test_bound (T : ℝ) (β : ℝ→ℝ) (hβ : Continuous β)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ,0≤B ∧ ∀ i : Fin 4,
      ∀ᵐ w ∂(compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ)),
        |generatorTestWeights β φ i w|≤B := by
  obtain ⟨A,hA⟩:=isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn β (Icc 0 T) from hβ.continuousOn)
  obtain ⟨_,M,_,hM,_,_,hb⟩:=smooth_compact_test_generator_bounds φ hφ hc
  refine ⟨|A| * M,mul_nonneg (abs_nonneg _) hM,?_⟩
  intro i
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with w hw
  have hat : |β w.1|≤|A| :=
    (show |β w.1|≤A by simpa only [Real.norm_eq_abs] using hA w.1 hw).trans (le_abs_self _)
  have hB : |(partialX (partialX φ) w.2-partialX φ w.2)/2|≤M := by
    rw [abs_div,show |(2:ℝ)|=2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (abs_sub _ _).trans (by linarith [(hb w.2).1,(hb w.2).2.1])
  have hY : |partialY (partialY φ) w.2/2|≤M := by
    rw [abs_div,show |(2:ℝ)|=2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    linarith [(hb w.2).2.2.2.1]
  fin_cases i
  · change |β w.1*((partialX (partialX φ) w.2-partialX φ w.2)/2)|≤_
    rw [abs_mul]
    exact mul_le_mul hat hB (abs_nonneg _) (abs_nonneg _)
  · change |β w.1*partialY (partialX φ) w.2|≤_
    rw [abs_mul]
    exact mul_le_mul hat (hb w.2).2.2.1 (abs_nonneg _) (abs_nonneg _)
  · change |β w.1*(partialY (partialY φ) w.2/2)|≤_
    rw [abs_mul]
    exact mul_le_mul hat hY (abs_nonneg _) (abs_nonneg _)
  · change |β w.1*partialY φ w.2|≤_
    rw [abs_mul]
    exact mul_le_mul hat (hb w.2).2.2.2.2 (abs_nonneg _) (abs_nonneg _)

/-- Bounded test passage with the conventional test-times-flux order. -/
theorem l1_weighted_pairing_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (fn : ℕ→Ω→ℝ) (f ψ : Ω→ℝ) (hfni : ∀ n,Integrable (fn n) μ)
    (hfi : Integrable f μ) (hψ : AEStronglyMeasurable ψ μ)
    (B : ℝ) (hB : 0≤B) (hb : ∀ᵐ x ∂μ,|ψ x|≤B)
    (hconv : Tendsto (fun n=>∫ x,|fn n x-f x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x=>ψ x*f x) μ ∧
    Tendsto (fun n=>∫ x,ψ x*fn n x ∂μ) atTop (𝓝 (∫ x,ψ x*f x ∂μ)) := by
  refine ⟨hfi.bdd_mul hψ (hb.mono (fun x hx=>by simpa only [Real.norm_eq_abs] using hx)),?_⟩
  simpa only [mul_comm] using l1_test_integral_tendsto fn f ψ B hfni hfi hψ hB hb hconv

end
end LSV
