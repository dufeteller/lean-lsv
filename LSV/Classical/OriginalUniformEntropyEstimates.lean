import LSV.Classical.OriginalUniformEntropyEnergy
import LSV.Classical.ActualUniformSourceBudget
import LSV.Classical.OriginalUniformJBudgets
import LSV.Classical.OriginalUniformHBudgets
import LSV.Classical.OriginalUniformHxBudgets

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The uniform positive-time source budget is a conclusion of the original
coefficient assumptions. H1 is represented by its two spatial weak derivatives;
the other sources use only eta_y, ell_x, ell_y and rho_y. No derivative of b,
rho_x, time regularity, scalar score estimate or conditional moment estimate is
assumed. The scalar and nonlinear densities are the constructed ones. -/
theorem classical_actual_uniform_entropy_source_budget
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
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < d.T) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      (∫ t in (δ/2)..d.T, |S.limitEntropySource L t|) ≤ R := by
  obtain ⟨CH,hCH,hH⟩ := d.classical_actual_uniform_H_budget hT lam hlam μ₀ hi₀ h
  obtain ⟨CJ,hCJ,hJ⟩ := d.classical_actual_uniform_J_budget hT lam hlam μ₀ hi₀
    K hK D DD hDm hDDm hb hsec
  obtain ⟨CX,hCX,hX⟩ := d.classical_actual_uniform_Hx_budget hT lam hlam μ₀ hi₀ h
  let R := (d.T-δ/2)*((2*CH+CJ*(1+1/(δ/2))/2+CX/2)/(1-d.rhoStar))
  have hhalf : 0 < δ/2 := by positivity
  have hhalfT : δ/2 < d.T := by linarith
  have hR : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg (sub_nonneg.mpr hhalfT.le)
      (div_nonneg (by positivity) (by linarith [d.rhoStar_lt_one]))
  refine ⟨R,hR,?_⟩
  intro n
  dsimp only
  intro S L
  exact S.actual_source_interval_budget_of_components
    (d.classicalScalarCurve_profile hT n lam hlam.le μ₀) L (δ/2) CH CJ CX
    hhalf hhalfT hCJ (hH n S L) (hJ n S L) (hX n S L)

/-- Uniform entropy and dissipation estimates from the original real-factor
assumptions, on the SAME constructed periodic density family. No source,
coercivity, energy, initial entropy, or density positivity premise remains.
The constants are chosen before the torus index and the nonlinear limits.
This closes the uniform entropy block, not whole-space compactness or the
stochastic reconstruction. -/
theorem classical_actual_uniform_entropy_estimates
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
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < d.T) :
    ∃ C U B : ℝ, 0 ≤ C ∧ 0 ≤ U ∧ 0 ≤ B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ r : S.DissipationRepresentative L, ∃ H : ℝ → ℝ, ∃ hterminal : ℝ,
        S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 d.T)] H ∧
        LocallyBoundedVariationOn H (Ioo 0 d.T) ∧
        (∀ t ∈ Ioo 0 d.T, ContinuousWithinAt H (Ici t) t) ∧
        Tendsto H (𝓝[<] d.T) (𝓝 hterminal) ∧
        (∀ t ∈ Ico δ d.T, -C ≤ H t ∧ H t ≤ U) ∧
        -C ≤ hterminal ∧ hterminal ≤ U ∧
        (∫ t in δ..d.T, r.timeEnergy t) ≤ B := by
  obtain ⟨R,_,hsource⟩ := d.classical_actual_uniform_entropy_source_budget hT lam hlam μ₀ hi₀
    h K hK D DD hDm hDDm hb hsec δ hδ hδT
  exact d.classical_actual_uniform_entropy_energy_of_source_budget
    hT lam hlam μ₀ hi₀ δ R hδ hδT hsource

end OriginalLSVCoefficientValues
end
end LSV
