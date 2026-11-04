import LSV.ActualConditionalEntropyLimit

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Any finite collection of continuous spatial fields gives a genuine
integrable space-time cell field. This applies to the actual entropy fields. -/
theorem finiteCell_spatial_field_integrable {N : ℕ} (τ Lx Ly : ℝ)
    (F : Fin N → ℝ × ℝ → ℝ) (hF : ∀ i, Continuous (F i)) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => finiteCellStep τ (fun i => F i w.2) w.1)
      (volume.prod (rectangleMeasure Lx Ly)) := by
  have hi (i : Fin N) : Integrable
      (fun w : ℝ × (ℝ × ℝ) => (gridTimeCell τ i).indicator (fun _ => F i w.2) w.1)
      (volume.prod (rectangleMeasure Lx Ly)) := by
    have ht : Integrable ((gridTimeCell τ i).indicator (fun _ : ℝ => (1:ℝ))) volume :=
      (integrableOn_const (s:=gridTimeCell τ i) (C:=(1:ℝ)) (by simp [gridTimeCell])).integrable_indicator measurableSet_Ioc
    have hz : Integrable (F i) (rectangleMeasure Lx Ly) := continuous_rect_integrable Lx Ly (fun x y => F i (x,y)) (hF i)
    apply (ht.mul_prod hz).congr
    exact ae_of_all _ (fun w => by by_cases h : w.1∈gridTimeCell τ i <;> simp [h])
  exact integrable_finsetSum _ (fun i _ => hi i)

/-- Integration of an actual finite spatial cell field commutes with the
finite interpolation. All finite-field integrability is proved here. -/
theorem finiteCell_spatial_integral {N : ℕ} (τ Lx Ly t : ℝ)
    (F : Fin N → ℝ × ℝ → ℝ) (hF : ∀ i, Continuous (F i)) :
    (∫ z, finiteCellStep τ (fun i => F i z) t ∂rectangleMeasure Lx Ly)=
      finiteCellStep τ (fun i => ∫ z, F i z ∂rectangleMeasure Lx Ly) t := by
  unfold finiteCellStep
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases ht : t∈gridTimeCell τ i
    · simp only [Set.indicator_of_mem ht]
    · simp only [Set.indicator_of_notMem ht,integral_zero]
  · intro i _
    by_cases ht : t∈gridTimeCell τ i
    · simp only [Set.indicator_of_mem ht]
      exact continuous_rect_integrable Lx Ly (fun x y => F i (x,y)) (hF i)
    · simp only [Set.indicator_of_notMem ht]; simp

end
end LSV
