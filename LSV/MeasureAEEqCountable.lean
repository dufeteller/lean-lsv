import LSV.ScalarOccupationDensitySlices
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section

/-- On a standard Borel space, a common null set identifies two families
of measures from their setwise a.e. equalities. Only the first family needs
to be finite; no uniform bound or kernel assumption is imposed. -/
theorem measures_ae_eq_of_setwise_ae
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    (m : Measure A) (μ ν : A→Measure B) [∀ a,IsFiniteMeasure (μ a)]
    (h : ∀ s,MeasurableSet s→∀ᵐ a ∂m,μ a s=ν a s) : μ=ᵐ[m]ν := by
  obtain ⟨f,hf⟩:=exists_measurableEmbedding_real B
  have hr : ∀ r : ℚ,∀ᵐ a ∂m,(μ a).map f (Iic (r:ℝ))=(ν a).map f (Iic (r:ℝ)) := by
    intro r
    filter_upwards [h (f ⁻¹' Iic (r:ℝ)) (measurableSet_Iic.preimage hf.measurable)] with a ha
    simpa only [Measure.map_apply hf.measurable measurableSet_Iic] using ha
  have hu : ∀ᵐ a ∂m,(μ a).map f univ=(ν a).map f univ := by
    filter_upwards [h univ MeasurableSet.univ] with a ha
    simpa only [Measure.map_apply hf.measurable MeasurableSet.univ,preimage_univ] using ha
  filter_upwards [ae_all_iff.mpr hr,hu] with a ha hau
  apply hf.map_injective
  apply ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat _ hau
  intro s hs
  simp only [iUnion_singleton_eq_range,mem_range] at hs
  obtain ⟨r,rfl⟩:=hs
  exact ha r

end
end LSV
