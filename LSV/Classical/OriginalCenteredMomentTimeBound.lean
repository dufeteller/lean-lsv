import LSV.Classical.OriginalUniformMomentTimeBound
import LSV.CompactSpatialTestDescent

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem centeredLaw_test_moment_eq (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ)
    (h : C(UnitAddTorus (Fin 2),ℝ))
    (he : ∀ z, h z=φ (centeredTorusRepresentative g.initial.Lx g.initial.Ly z))
    (t : ℝ) :
    (∫ z, φ z ∂(S.centeredLaw hg L t : Measure (ℝ × ℝ)))=S.actualLawMoment hg L h t := by
  change (∫ z, φ z ∂Measure.map (centeredTorusRepresentative g.initial.Lx g.initial.Ly)
    (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))=_
  rw [integral_map_of_stronglyMeasurable
    (centeredTorusRepresentative_measurable _ _) hφ.stronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (fun z => (he z).symm))

end ClassicalSelectedFiniteDensitySequence

namespace OriginalLSVCoefficientValues

/-- The concrete centred laws satisfy a common temporal modulus against
all compact smooth tests supported inside the expanding cell. The test
periodization is constructed, not supplied by the caller. -/
theorem classical_actual_uniform_centered_moment_time_bound (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ))) :
    ∃ C : ℝ, 0≤C ∧ ∀ R : ℝ, ∀ n : ℕ, R<driftTorusRadius n →
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ →
      (∀ z, R≤|z.1| → φ z=0) → (∀ z, R≤|z.2| → φ z=0) →
      ∀ M : ℝ, 0≤M → LSVGeneratorTestBound φ M →
      ∀ s∈Icc 0 d.T, ∀ t∈Icc 0 d.T,
        |(∫ z, φ z ∂(S.centeredLaw hg L t : Measure (ℝ × ℝ)))-
         (∫ z, φ z ∂(S.centeredLaw hg L s : Measure (ℝ × ℝ)))|≤M*C*|t-s| := by
  obtain ⟨C,hC,hbudget⟩ := d.classical_actual_uniform_moment_time_bound hT lam hlam μ₀ hi₀
  refine ⟨C,hC,?_⟩
  intro R n hn
  dsimp only
  intro S L φ hφ hzx hzy M hM hTest s hs t ht
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  have hRx : R<g.initial.Lx/2 := by change R<(2*driftTorusRadius n)/2; linarith
  have hRy : R<g.initial.Ly/2 := by change R<(2*driftTorusRadius n)/2; linarith
  obtain ⟨h,hh,hb,he⟩ := compact_spatial_test_descends g.initial.Lx g.initial.Ly
    R M g.initial.hLx g.initial.hLy hRx hRy φ hφ hzx hzy hTest
  rw [S.centeredLaw_test_moment_eq hg L φ hφ.continuous h he t,
    S.centeredLaw_test_moment_eq hg L φ hφ.continuous h he s]
  exact hbudget n S L h hh M hM hb s hs t ht

end OriginalLSVCoefficientValues
end
end LSV
