import LSV.Classical.WeakEntropyCoercivity
import LSV.Classical.OriginalInverseFactorBudget

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The weak coercivity constant is selected before the expanding-torus
index, the solved Fourier family, the strong limit, and the representative
of its dissipation. No finite-grid inverse-factor supremum is used. -/
theorem classical_actual_uniform_weak_entropy_coercivity
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) :
    ∃ Q : ℝ,0<Q ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g,∀ L : S.StrongDensityLimit,
      ∀ r : S.DissipationRepresentative L,∀ᵐ t ∂activeTimeMeasure d.T,
        Real.log 2≤S.limitConditionalEntropy L t →
          Real.exp (2*S.limitConditionalEntropy L t)≤4*Q*r.timeEnergy t := by
  obtain ⟨Q,hQ,hbudget⟩ := d.classical_actual_uniform_inverse_factor_budget hT lam hlam μ₀ hi₀
  refine ⟨Q,hQ,?_⟩
  intro n
  dsimp only
  intro S L r
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  have hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  have hLy : 1≤g.initial.Ly := by
    change 1≤2*driftTorusRadius n
    dsimp only [driftTorusRadius]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hc := r.actual_weak_entropy_threshold_coercivity hg hLy
  filter_upwards [hc,hbudget n S L] with t ht hbt
  exact ht Q hbt.2

end OriginalLSVCoefficientValues
end
end LSV
