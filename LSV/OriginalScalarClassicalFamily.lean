import LSV.ScalarConstructedClassicalDensity
import LSV.OriginalScalarWeakInput

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Actual classical scalar density for every concrete approximation from
the book. No candidate solution, score bound or convergence hypothesis is
passed to this constructor. -/
def scalarClassicalDensity (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    ClassicalPeriodicScalarDensity (d.scalarWeakInput hT n lam hlam μ₀) :=
  (d.scalarWeakInput hT n lam hlam μ₀).classicalDensity

/-- The recovered density starts from the previously constructed Gaussian
marginal, pointwise on the entire real line. -/
theorem scalarClassicalDensity_initial (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (x : ℝ) :
    (d.scalarClassicalDensity hT n lam hlam μ₀).jet 0 (0,x)=
      gaussianInitialMarginal (2*driftTorusRadius n) (initialGaussianVariance n lam) μ₀ x := by
  rw [(d.scalarClassicalDensity hT n lam hlam μ₀).initial,
    (d.scalarWeakInput_identification hT n lam hlam μ₀).2]

/-- Concrete positive mass-one marginal, without closing the separate
uniform-score estimate or identification with the whole-line scalar target. -/
theorem scalarClassicalDensity_positive_mass (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    (∀ x, 0<(d.scalarClassicalDensity hT n lam hlam μ₀).jet 0 (t,x)) ∧
    (∫ x in Icc 0 (2*driftTorusRadius n),
      (d.scalarClassicalDensity hT n lam hlam μ₀).jet 0 (t,x))=1 :=
  ⟨(d.scalarClassicalDensity hT n lam hlam μ₀).positive t ht,
    (d.scalarClassicalDensity hT n lam hlam μ₀).mass t ht⟩

end OriginalLSVCoefficientValues
end
end LSV
