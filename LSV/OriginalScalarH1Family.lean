import LSV.OriginalScalarWeakFamily
import LSV.ScalarH1Flux

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Each concrete scalar approximation from the original coefficient and
initial law has H1 spatial regularity. No scalar solution, score estimate,
lower bound for q_n, or convergence premise is supplied by the caller.
This assertion is for every n separately; it does not claim uniform H1 norms
over the growing tori or classical positivity/smoothness. -/
theorem scalarDensity_H1 (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let q := d.scalarDensity hT n lam hlam μ₀
    let a := (d.scalarWeakInput hT n lam hlam μ₀).a
    let L := 2*driftTorusRadius n
    ∃ Q : ℝ × ℝ → ℝ,
      HasScalarPeriodicWeakDerivative d.T L q Q ∧
      HasScalarPeriodicWeakDerivative d.T L (fun tx => a tx*q tx)
        (fun tx => a tx*Q tx+partialY a tx*q tx) ∧
      Integrable (fun tx => (q tx)^2) (activePriceMeasure d.T L) ∧
      Integrable (fun tx => (Q tx)^2) (activePriceMeasure d.T L) ∧
      Integrable (fun tx => (a tx*q tx)^2) (activePriceMeasure d.T L) ∧
      Integrable (fun tx => (a tx*Q tx+partialY a tx*q tx)^2) (activePriceMeasure d.T L) :=
  (d.scalarWeakInput hT n lam hlam μ₀).weakDensity_and_flux_H1

end OriginalLSVCoefficientValues
end
end LSV
