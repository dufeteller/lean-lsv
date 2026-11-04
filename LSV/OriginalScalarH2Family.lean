import LSV.OriginalScalarWeakFamily
import LSV.ScalarConstructedTimeDerivative

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Fixed-torus parabolic regularity for each scalar density produced from
the original LSV coefficients and initial law. All weak derivatives concern
the SAME q_n. Higher derivatives of a_n are consequences of its construction,
not extra assumptions on the original Borel-in-time coefficient a.
This does not assert n-uniform H2 bounds or classical strict positivity. -/
theorem scalarDensity_parabolic_H2 (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let q := d.scalarDensity hT n lam hlam μ₀
    let a := (d.scalarWeakInput hT n lam hlam μ₀).a
    let L := 2*driftTorusRadius n
    ∃ Q R : ℝ × ℝ → ℝ,
      let D := fun tx => (a tx*R tx+(2*partialY a tx+a tx)*Q tx+
        (partialY (partialY a) tx+partialY a tx)*q tx)/2
      HasScalarPeriodicWeakDerivative d.T L q Q ∧
      HasScalarPeriodicWeakDerivative d.T L Q R ∧
      HasScalarPeriodicWeakTimeDerivative d.T L q D ∧
      Integrable (fun tx => (q tx)^2) (activePriceMeasure d.T L) ∧
      Integrable (fun tx => (Q tx)^2) (activePriceMeasure d.T L) ∧
      Integrable (fun tx => (R tx)^2) (activePriceMeasure d.T L) ∧
      Integrable (fun tx => (D tx)^2) (activePriceMeasure d.T L) :=
  (d.scalarWeakInput hT n lam hlam μ₀).weakDensity_parabolic_H2

end OriginalLSVCoefficientValues
end
end LSV
