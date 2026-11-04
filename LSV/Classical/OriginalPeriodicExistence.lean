import LSV.Classical.PeriodicCalibratedGeneratorExistence
import LSV.Classical.OriginalProfile

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Fixed-torus nonlinear existence from the original coefficient VALUES
and the original initial probability. The scalar density, finite systems,
common strong limit, conditional fluxes and continuous law are all constructed.
No globally smooth time extension of q is used; no nonlinear solution,
compactness or source estimate is supplied as a premise. This is not yet
the expanding-torus theorem or stochastic reconstruction. -/
theorem original_periodic_calibrated_law (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let g := d.classicalScalarCurve hT n lam hlam μ₀
    let hg := d.classicalScalarCurve_profile hT n lam hlam μ₀
    ∃ S : ClassicalSelectedFiniteDensitySequence g, ∃ L : S.StrongDensityLimit,
      Continuous (S.torusLawReal hg L) ∧
      S.torusLawReal hg L 0=g.initialTorusLaw ∧
      (∀ t : ℝ, ∀ ht : t ∈ Icc 0 g.T,
        ProbabilityMeasure.map (S.torusLawReal hg L t) (fun z : UnitAddTorus (Fin 2) => z 0)=g.scalarTorusLaw ⟨t,ht⟩) ∧
      Integrable (S.torusEffectiveVariance L) (S.lawOccupation hg L) ∧
      Integrable (S.torusMixedCovariance L) (S.lawOccupation hg L) ∧
      Integrable S.torusFactorDiffusion (S.lawOccupation hg L) ∧
      Integrable S.torusFactorDrift (S.lawOccupation hg L) ∧
      (∀ w : ℝ × UnitAddTorus (Fin 2), w.1 ∈ Icc 0 g.T → ∀ u v : ℝ,
        0 ≤ S.torusEffectiveVariance L w*u^2+2*S.torusMixedCovariance L w*u*v+S.torusFactorDiffusion w*v^2) ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → PeriodicXY φ g.initial.Lx g.initial.Ly →
      ∀ β β' : ℝ → ℝ, ∀ K : NNReal, LipschitzWith K β → Continuous β' →
      (∀ t, HasDerivAt β (β' t) t) → β g.T=0 →
      ∃ f : C(UnitAddTorus (Fin 2),ℝ),
        (∀ z, f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=φ z) ∧
        (∫ t, ∫ z, β' t*f z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)+
        (∫ t, ∫ z, β t*S.torusGenerator L φ (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)+
        β 0*(∫ z, f z ∂(g.initialTorusLaw : Measure (UnitAddTorus (Fin 2))))=0 := by
  exact (d.classicalScalarCurve hT n lam hlam μ₀).exists_periodic_calibrated_law_generator
    (d.classicalScalarCurve_profile hT n lam hlam μ₀)

end OriginalLSVCoefficientValues
end
end LSV
