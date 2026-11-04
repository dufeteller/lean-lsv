import LSV.OriginalScalarWeakInput
import LSV.ScalarConstructedEvolution
import LSV.ScalarPeriodicWeakDerivative
import LSV.ScalarOccupationMeasure
import LSV.ScalarWeakProduct

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem scalarWeakInput_bounds (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    ∀ z, d.amin≤(d.scalarWeakInput hT n lam hlam μ₀).a z ∧
      (d.scalarWeakInput hT n lam hlam μ₀).a z≤d.amax := by
  intro z
  change d.amin≤originalLocalVarianceApproximation d.T d.amin n d.a
    (z.1,z.2-driftTorusRadius n) ∧ _
  exact joinedCoefficientApproximation_bounds n (extendedFactorDiffusion d.T d.amin d.a)
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable)
    d.amin d.amax d.amin ⟨le_rfl,d.amin_le_amax⟩
    (local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds)
    z.1 (z.2-driftTorusRadius n)

/-- The entire family is selected from the original coefficients and initial
law. No family of scalar solutions or score budgets is an input. -/
def scalarLaw (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    ℝ → ProbabilityMeasure UnitAddCircle := (d.scalarWeakInput hT n lam hlam μ₀).weakLaw

def scalarDensity (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) : ℝ × ℝ → ℝ :=
  (d.scalarWeakInput hT n lam hlam μ₀).weakDensity

theorem scalarLaw_continuous (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    Continuous (d.scalarLaw hT n lam hlam μ₀) :=
  (d.scalarWeakInput hT n lam hlam μ₀).weakLaw_continuous

/-- Occupation and Fisher regularity of each actual approximation. The
Fisher constant here is local to n; the uniform score upgrade is still open. -/
theorem scalarDensity_properties (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let q := d.scalarDensity hT n lam hlam μ₀
    let L := 2*driftTorusRadius n
    Integrable q (volume.prod (volume.restrict (Icc 0 L))) ∧
    (∀ᵐ ty ∂volume.prod (volume.restrict (Icc 0 L)), 0≤q ty) ∧
    (∀ᵐ t ∂compactTimeMeasure d.T, (∫ y in Icc 0 L, q (t,y))=1) ∧
    (∀ h : C(UnitAddCircle,ℝ),
      (fun t => ∫ z, h z ∂(d.scalarLaw hT n lam hlam μ₀ t : Measure UnitAddCircle)) =ᵐ[compactTimeMeasure d.T]
        (fun t => ∫ y in Icc 0 L, q (t,y)*h ((y/L : ℝ) : UnitAddCircle))) ∧
    ∃ Q : ℝ × ℝ → ℝ, HasScalarPeriodicWeakDerivative d.T L q Q ∧
      Integrable (fun ty => (Q ty)^2/q ty) (activePriceMeasure d.T L) ∧
      (∀ ty, q ty=0 → Q ty=0) := by
  let I := d.scalarWeakInput hT n lam hlam μ₀
  refine ⟨I.weakDensity_integrable,I.weakDensity_nonnegative,I.weakDensity_mass_one,
    I.weakLaw_occupation_moments,?_⟩
  obtain ⟨Q,hw,hi,hz,_⟩ := I.weakDensity_fisher_regular
  exact ⟨Q,hw,hi,hz⟩

/-- The weak initial trace is the explicit Gaussian marginal, at every
evaluation time rather than just almost everywhere. -/
theorem scalarLaw_initial_evolution (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (h : C(UnitAddCircle,ℝ))
    (hs : ContDiff ℝ ∞ (fun y : ℝ => h ((y/(2*driftTorusRadius n) : ℝ) : UnitAddCircle)))
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    (∫ z, h z ∂(d.scalarLaw hT n lam hlam μ₀ t : Measure UnitAddCircle))=
      (∫ y in Icc 0 (2*driftTorusRadius n),
        gaussianInitialMarginal (2*driftTorusRadius n) (initialGaussianVariance n lam) μ₀ y*
          h ((y/(2*driftTorusRadius n) : ℝ) : UnitAddCircle))+
      ∫ s in 0..t, (d.scalarWeakInput hT n lam hlam μ₀).weakGeneratorMoment h s := by
  have he := (d.scalarWeakInput hT n lam hlam μ₀).weakMoment_initial_evolution h hs t ht
  rw [(d.scalarWeakInput_identification hT n lam hlam μ₀).2] at he
  exact he

/-- Uniform temporal weak control for the concrete expanding-torus family.
Only the physical test derivative bounds enter, so the displayed constant
has no approximation index, score or initial-density norm. -/
theorem scalarLaw_uniform_time_bound (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (h : C(UnitAddCircle,ℝ))
    (hs : ContDiff ℝ ∞ (fun y : ℝ => h ((y/(2*driftTorusRadius n) : ℝ) : UnitAddCircle)))
    (C₁ C₂ : ℝ)
    (h₁ : ∀ y, |deriv (fun y => h ((y/(2*driftTorusRadius n) : ℝ) : UnitAddCircle)) y|≤C₁)
    (h₂ : ∀ y, |deriv (deriv (fun y => h ((y/(2*driftTorusRadius n) : ℝ) : UnitAddCircle))) y|≤C₂)
    (s t : ℝ) (hsI : s∈Icc 0 d.T) (htI : t∈Icc 0 d.T) :
    |(∫ z, h z ∂(d.scalarLaw hT n lam hlam μ₀ t : Measure UnitAddCircle))-
      (∫ z, h z ∂(d.scalarLaw hT n lam hlam μ₀ s : Measure UnitAddCircle))|≤
      d.amax/2*(C₂+C₁)*|t-s| :=
  (d.scalarWeakInput hT n lam hlam μ₀).weakMoment_time_bound h hs d.amax C₁ C₂
    (fun z => (d.scalarWeakInput_bounds hT n lam hlam μ₀ z).2) h₁ h₂ s t hsI htI

/-- The concrete q_n solves its density equation, with the concrete smoothed
coefficient and Gaussian initial marginal, without a supplied scalar solution. -/
theorem scalarDensity_equation (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hp : Function.Periodic χ (2*driftTorusRadius n))
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) (hβ' : Continuous β')
    (hd : ∀ t, HasDerivAt β (β' t) t) (hterminal : β d.T=0) :
    let q := d.scalarDensity hT n lam hlam μ₀
    let L := 2*driftTorusRadius n
    (∫ ty, q ty*(β' ty.1*χ ty.2) ∂activePriceMeasure d.T L)+
      (∫ ty, q ty*(β ty.1*(originalLocalVarianceApproximation d.T d.amin n d.a
        (ty.1,ty.2-driftTorusRadius n)/2*(deriv (deriv χ) ty.2-deriv χ ty.2)))
        ∂activePriceMeasure d.T L)+
      β 0*(∫ y in Icc 0 L, gaussianInitialMarginal L (initialGaussianVariance n lam) μ₀ y*χ y)=0 := by
  have he := (d.scalarWeakInput hT n lam hlam μ₀).weakDensity_equation χ hχ hp β β' K hβ hβ' hd hterminal
  rw [(d.scalarWeakInput_identification hT n lam hlam μ₀).2] at he
  exact he

theorem scalarDensity_flux_derivatives (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let q := d.scalarDensity hT n lam hlam μ₀
    let a := (d.scalarWeakInput hT n lam hlam μ₀).a
    let L := 2*driftTorusRadius n
    ∃ Q : ℝ × ℝ → ℝ,
      HasScalarPeriodicWeakDerivative d.T L q Q ∧
      HasScalarPeriodicWeakDerivative d.T L (fun ty => a ty*q ty)
        (fun ty => a ty*Q ty+partialY a ty*q ty) ∧
      Integrable (fun ty => (Q ty)^2/q ty) (activePriceMeasure d.T L) ∧
      (∀ ty, q ty=0 → Q ty=0) :=
  (d.scalarWeakInput hT n lam hlam μ₀).weakDensity_and_flux_derivatives

end OriginalLSVCoefficientValues
end
end LSV
