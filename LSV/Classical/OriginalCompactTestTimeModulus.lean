import LSV.Classical.OriginalCenteredMomentTimeBound
import LSV.SmoothCompactTestBounds

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Every smooth compact test has a temporal modulus uniform over the
tail of the actual expanding-torus sequence. Its radius, derivative bound,
and the finite exceptional prefix are all derived, not assumptions. -/
theorem classical_actual_centered_smooth_test_time_modulus (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ A : ℝ, 0≤A ∧ ∃ N : ℕ, ∀ n≥N,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ s∈Icc 0 d.T, ∀ t∈Icc 0 d.T,
        |(∫ z, φ z ∂(S.centeredLaw hg L t : Measure (ℝ × ℝ)))-
         (∫ z, φ z ∂(S.centeredLaw hg L s : Measure (ℝ × ℝ)))|≤A*|t-s| := by
  obtain ⟨C,hC,hbudget⟩ := d.classical_actual_uniform_centered_moment_time_bound hT lam hlam μ₀ hi₀
  obtain ⟨R,M,hR,hM,hzx,hzy,hTest⟩ := smooth_compact_test_generator_bounds φ hφ hc
  obtain ⟨N,hN⟩ := exists_nat_gt R
  refine ⟨M*C,mul_nonneg hM hC,N,?_⟩
  intro n hn
  have hcast : (N:ℝ)≤n := by exact_mod_cast hn
  have hn' : R<driftTorusRadius n := by
    unfold driftTorusRadius
    have h0 := Nat.cast_nonneg (α:=ℝ) n
    linarith
  dsimp only
  intro S L s hs t ht
  exact hbudget R n hn' S L φ hφ hzx hzy M hM hTest s hs t ht

end OriginalLSVCoefficientValues
end
end LSV
