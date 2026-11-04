import LSV.Classical.OriginalUniformLawCoefficientBudgets
import LSV.Classical.ActualGeneratorMomentBound

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Uniform generator budget for the actual nonlinear periodic laws.
The constant is chosen before the torus, the chosen solution and the test.
There is no initial price moment and no boundedness assumption on b. -/
theorem classical_actual_uniform_generator_budget (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ))) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ →
      ∀ M : ℝ, 0≤M → LSVGeneratorTestBound φ M →
      ∀ᵐ t ∂compactTimeMeasure d.T,
        Integrable (fun z => S.torusGenerator L φ (t,z))
          (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∧
        (∫ z, |S.torusGenerator L φ (t,z)|
          ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤M*C := by
  obtain ⟨B,hB,hdrift⟩ := d.classical_actual_uniform_law_drift_budget hT lam hlam μ₀ hi₀
  let C := (1+d.etaMax/2)*d.amax+d.etaMax/2+d.etaMax^2/2+B
  have haMax : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  have heMax : 0≤d.etaMax := d.etaMax_pos.le
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro n
  dsimp only
  intro S L φ hφ M hM hTest
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  have ht : ∀ᵐ t ∂compactTimeMeasure d.T, t∈Icc 0 d.T :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [ht,d.classical_actual_law_variance_budget hT n lam hlam.le μ₀ S L,
    hdrift n S L] with t ht ha hb
  exact S.actual_generator_moment_bound hg L t ht φ hφ M d.amax d.etaMax B
    hM heMax (fun y => ⟨(d.classical_eta_global_bounds hT n lam hlam.le μ₀ t y).1.le,
      (d.classical_eta_global_bounds hT n lam hlam.le μ₀ t y).2⟩)
    ha.1 hb.1 ha.2 hb.2 hTest

end OriginalLSVCoefficientValues
end
end LSV
