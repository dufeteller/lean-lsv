import LSV.Classical.OriginalUniformEntropyEstimates
import LSV.Classical.OriginalPeriodicEntropyExistence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- One family of genuinely constructed periodic limits and their weak
dissipation fields. The family is selected once, independently of the later
positive-time interval or Sobolev exponent. `periodicEntropyFamily_nonempty`
constructs it; this is not an assumption of the whole-space construction. -/
structure PeriodicEntropyFamily (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) where
  systems : ∀ n : ℕ, ClassicalSelectedFiniteDensitySequence
    (d.classicalScalarCurve hT n lam hlam μ₀)
  limit : ∀ n : ℕ, (systems n).StrongDensityLimit
  dissipation : ∀ n : ℕ, (systems n).DissipationRepresentative (limit n)

/-- Each member is obtained from the finite nonlinear systems, their actual
strong limit and the derived weak dissipation. No joint solution is an input. -/
theorem periodicEntropyFamily_nonempty (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 ≤ lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    Nonempty (d.PeriodicEntropyFamily hT lam hlam μ₀) := by
  have hex (n : ℕ) : ∃ S : ClassicalSelectedFiniteDensitySequence
      (d.classicalScalarCurve hT n lam hlam μ₀),
      ∃ L : S.StrongDensityLimit, Nonempty (S.DissipationRepresentative L) := by
    obtain ⟨S,L,_⟩ := d.original_periodic_calibrated_law hT n lam hlam μ₀
    exact ⟨S,L,S.actual_dissipation_representative_exists
      (d.classicalScalarCurve_profile hT n lam hlam μ₀) L⟩
  choose S L h using hex
  exact ⟨⟨S,L,fun n => Classical.choice (h n)⟩⟩

/-- Fix the same periodic family for every subsequent estimate and extraction. -/
def periodicEntropyFamily (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    d.PeriodicEntropyFamily hT lam hlam μ₀ :=
  Classical.choice (d.periodicEntropyFamily_nonempty hT lam hlam μ₀)

/-- Uniform entropy bounds for one family chosen BEFORE delta. In particular,
changing the time interval never selects a different density or dissipation.
The selection contains no compactness claim on expanding tori. -/
theorem periodicEntropyFamily_uniform_entropy
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 < lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z|+|DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x))) :
    let F := d.periodicEntropyFamily hT lam hlam.le μ₀
    ∀ δ : ℝ, 0 < δ → δ < d.T →
    ∃ C U B : ℝ, 0 ≤ C ∧ 0 ≤ U ∧ 0 ≤ B ∧ ∀ n : ℕ,
      ∃ H : ℝ → ℝ, ∃ hterminal : ℝ,
        (F.systems n).limitConditionalEntropy (F.limit n)
          =ᵐ[volume.restrict (Ioo 0 d.T)] H ∧
        LocallyBoundedVariationOn H (Ioo 0 d.T) ∧
        (∀ t ∈ Ioo 0 d.T, ContinuousWithinAt H (Ici t) t) ∧
        Tendsto H (𝓝[<] d.T) (𝓝 hterminal) ∧
        (∀ t ∈ Ico δ d.T, -C ≤ H t ∧ H t ≤ U) ∧
        -C ≤ hterminal ∧ hterminal ≤ U ∧
        (∫ t in δ..d.T, (F.dissipation n).timeEnergy t) ≤ B := by
  intro F δ hδ hδT
  obtain ⟨C,U,B,hC,hU,hB,hu⟩ := d.classical_actual_uniform_entropy_estimates
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec δ hδ hδT
  exact ⟨C,U,B,hC,hU,hB,fun n => hu n (F.systems n) (F.limit n) (F.dissipation n)⟩

end OriginalLSVCoefficientValues
end
end LSV
