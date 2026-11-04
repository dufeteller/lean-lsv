import LSV.ConcreteInitialGaussianBudget
import LSV.Classical.PeriodicGaussianLawIdentity

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The previous occupation budget now accepts the constructed initial
density itself. There is no assumed equality of initial measures. Existence
of the scalar curve and the fixed-torus strong limit remain separate tasks. -/
theorem actual_gaussian_density_budget_from_initialDensity (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (Cd ηmax ε l₀ : ℝ)
    (hCd : 0≤Cd) (he : 0<ε) (hl : 0<l₀) (hεsmall : 8*l₀*ε≤1)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*l₀*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (hη : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly, g.timeEta (t,y)≤ηmax)
    (hb : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly,
      (y-g.initial.Ly/2)*g.timeDrift (t,y)≤Cd*(1+(y-g.initial.Ly/2)^2))
    (hp : g.initial.p=gaussianInitialDensity g.initial.Lx g.initial.Ly ε
      g.initial.hLx g.initial.hLy he μ₀) :
    let κ := (2/Real.pi)^2*factorRiccati (factorGaussianConstant Cd ηmax) ηmax l₀ g.T
    let F := fun w : ℝ × (ℝ × ℝ) => Real.exp (κ*(w.2.2-g.initial.Ly/2)^2)
    Integrable (fun w => L.density w*F w) S.occupationBase ∧
    (∫ w, L.density w*F w ∂S.occupationBase)≤
      g.T*(Real.exp l₀*(∫ z, Real.exp (2*l₀*z.2^2) ∂(μ₀ : Measure (ℝ × ℝ)))*
        ((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ)))) := by
  exact S.actual_gaussian_density_budget hg L Cd ηmax ε l₀ hCd he.le hl hεsmall μ₀ hi₀ hη hb
    (g.initialTorusLaw_gaussian ε he μ₀ hp)

end ClassicalSelectedFiniteDensitySequence
end
end LSV
