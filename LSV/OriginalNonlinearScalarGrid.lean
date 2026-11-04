import LSV.ClassicalScalarNonlinearGrid
import LSV.OriginalScalarClassicalFamily

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The new nonlinear input is actually produced from the original
coefficients and initial law. No scalar or nonlinear solution is supplied
by the caller, and no new coefficient derivatives are requested. -/
def classicalScalarCurve (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    ClassicalPeriodicScalarCurve where
  input := d.scalarWeakInput hT n lam hlam μ₀
  density := d.scalarClassicalDensity hT n lam hlam μ₀
  initial := d.initialData n lam hlam μ₀
  initialLx := rfl
  initial_q := rfl
  coeff := d.rectangleCoefficients n
  coeffLx := fun _ => rfl
  coeffLy := fun _ => rfl
  coeff_a := fun t => (d.rectangleCoefficients_identification n t).1
  rhoStar := d.rhoStar
  rhoStar_lt_one := d.rhoStar_lt_one
  correlation := by
    intro t ht z
    rw [(d.rectangleCoefficients_identification n t).2.2.2.2]
    exact d.periodicCoefficients_correlation.2 n t _

/-- Concrete finite nonlinear systems, on any prescribed approximation
torus and any finite time/Fourier grid. The marginal is the SAME q_n as in
the classical construction and its score estimates. Each step includes
the verified conditional entropy inequality and the actual nonlinear zero. -/
theorem original_finite_fourier_grid_exists (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (N : ℕ) (hN : 0<N) (m : ℕ) (κ : ℝ) (hκ : 0<κ) :
    let g := d.classicalScalarCurve hT n lam hlam μ₀
    ∃ D : Fin (N+1) → TorusLSVData,
      D 0=d.initialData n lam hlam μ₀ ∧
      (∀ k, (D k).Lx=2*driftTorusRadius n ∧ (D k).Ly=2*driftTorusRadius n ∧
        (D k).q=(fun x => (d.scalarClassicalDensity hT n lam hlam μ₀).jet 0 (g.time N k,x))) ∧
      (∀ k, rectIntegral (2*driftTorusRadius n) (2*driftTorusRadius n)
        (fun x y => (D k).p (x,y))=1) ∧
      ∀ i : Fin N, (g.toScalarGrid N hN).Step m κ i (D i.castSucc) (D i.succ) :=
  (d.classicalScalarCurve hT n lam hlam μ₀).finite_fourier_grid_exists N hN m κ hκ

/-- Check the fields that must not be altered while averaging the price
flux: variance may depend on price, rho needs no original x derivative,
and the factor drift is not differentiated. -/
theorem nonlinear_grid_factor_fields (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (N : ℕ) (hN : 0<N) (i : Fin N) :
    let g := d.classicalScalarCurve hT n lam hlam μ₀
    let c := (g.toScalarGrid N hN).coeff i
    c.V=(d.rectangleCoefficients n (g.time N i.succ)).V ∧
    c.rho=(d.rectangleCoefficients n (g.time N i.succ)).rho ∧
    c.eta=(d.rectangleCoefficients n (g.time N i.succ)).eta ∧
    c.b=(d.rectangleCoefficients n (g.time N i.succ)).b :=
  ⟨rfl,rfl,rfl,rfl⟩

end OriginalLSVCoefficientValues
end
end LSV
