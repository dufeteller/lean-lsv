import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualTemporalEntropyDissipation

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Fixed-torus existence and weak entropy from the original coefficient data.
The same selected finite systems, strong density limit and continuous laws
carry both the nonlinear equation and the entropy inequality. The weak fields
are constructed once and work for every admissible nonnegative temporal test.
No time-smooth extension of the scalar density is assumed. This theorem does
not yet claim uniform estimates on expanding tori or stochastic reconstruction. -/
theorem original_periodic_calibrated_law_with_entropy (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let g := d.classicalScalarCurve hT n lam hlam μ₀
    let hg := d.classicalScalarCurve_profile hT n lam hlam μ₀
    ∃ S : ClassicalSelectedFiniteDensitySequence g, ∃ L : S.StrongDensityLimit,
      (Continuous (S.torusLawReal hg L) ∧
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
        β 0*(∫ z, f z ∂(g.initialTorusLaw : Measure (UnitAddTorus (Fin 2))))=0) ∧
      ∃ Dx Dy : ℝ × (ℝ × ℝ) → ℝ,
        HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
          (S.limitCenteredPriceDensity L) Dx (1,0) ∧
        HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
          L.density Dy (0,1) ∧
        (∀ w, S.limitCenteredPriceDensity L w=0 → Dx w=0) ∧
        (∀ w, L.density w=0 → Dy w=0) ∧
        Integrable (S.actualWeakDissipation L Dx Dy)
          (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
        ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T →
          (∀ t, 0≤φ t) →
          Integrable (fun w => φ w.1*S.actualWeakDissipation L Dx Dy w)
            (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
          -(∫ t, deriv (φ : ℝ → ℝ) t*S.limitConditionalEntropy L t)+
            ((1-g.rhoStar)/8)*(∫ w, φ w.1*S.actualWeakDissipation L Dx Dy w
              ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)≤
                ∫ t, φ t*S.limitEntropySource L t := by
  obtain ⟨S,L,h⟩ := d.original_periodic_calibrated_law hT n lam hlam μ₀
  exact ⟨S,L,h,S.actual_entropy_dissipation_all_time_tests
    (d.classicalScalarCurve_profile hT n lam hlam μ₀) L⟩

end OriginalLSVCoefficientValues
end
end LSV
