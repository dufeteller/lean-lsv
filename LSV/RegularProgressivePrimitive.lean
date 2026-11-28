import LSV.DriftCorrectedProductAlgebra
import LSV.LocalizedEnergyPrimitive

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Repair only a single null set of paths of the actual L1 time primitive.
Signed densities are allowed; nonnegative densities additionally give an
everywhere increasing version. No moment of an inverse density is used. -/
theorem exists_regular_progressive_primitive
    (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T) [Fact ((0 : ℝ) ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U : Icc (0 : ℝ) d.T → Ω → ℝ) (hU : IsStronglyProgressive ℱ U)
    (hi : ∀ᵐ u ∂μ, IntegrableOn (fun s => d.progressiveRealExtension hT U s u) (Ioc 0 d.T)) :
    ∃ A : Icc (0 : ℝ) d.T → Ω → ℝ,
      StronglyAdapted (relativeCompletedFiltration μ ℱ) A ∧
      (∀ u, Continuous (A · u)) ∧ (∀ u, A ⊥ u = 0) ∧
      ((∀ t u, 0 ≤ U t u) → ∀ u, Monotone (A · u)) ∧
      (∀ᵐ u ∂μ, ∀ t, A t u = d.progressivePrimitive hT U t u) := by
  classical
  obtain ⟨G, hGae, hGm, hGsub⟩ :=
    Filter.IsMeasurablyGenerated.exists_measurable_subset hi
  let A := fun t u => if u ∈ G then d.progressivePrimitive hT U t u else 0
  have ha := d.progressivePrimitive_adapted hT ℱ U hU
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hG : MeasurableSet[relativeCompletedFiltration μ ℱ t] G := by
      refine ⟨hGm, univ, MeasurableSet.univ, ?_⟩
      filter_upwards [hGae] with u hu
      simp only [hu, mem_univ]
    exact ((ha t).mono (le_relativeCompletedFiltration μ ℱ t)).ite hG stronglyMeasurable_const
  · intro u
    by_cases hu : u ∈ G
    · simpa only [A, ite_eq_left hu] using d.progressivePrimitive_continuous hT U u (hGsub hu)
    · simpa only [A, ite_eq_right hu] using (continuous_const : Continuous (fun _ : Icc (0 : ℝ) d.T => (0 : ℝ)))
  · intro u
    simp [A, progressivePrimitive]
  · intro hn u
    by_cases hu : u ∈ G
    · intro s t hst
      simp only [A, ite_eq_left hu, progressivePrimitive]
      apply setIntegral_mono_set
        ((hGsub hu).mono_set (Ioc_subset_Ioc le_rfl t.2.2))
        (ae_of_all _ (fun r => hn _ u))
      exact ae_of_all _ (fun r hr => ⟨hr.1, hr.2.trans hst⟩)
    · simpa only [A, ite_eq_right hu] using (monotone_const : Monotone (fun _ : Icc (0 : ℝ) d.T => (0 : ℝ)))
  · filter_upwards [hGae] with u hu
    exact fun _ => ite_eq_left hu

end OriginalLSVCoefficientValues
end
end LSV
