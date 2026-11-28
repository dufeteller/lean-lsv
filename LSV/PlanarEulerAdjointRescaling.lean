import LSV.PlanarAdjointGaussianRescaling
import LSV.PlanarEulerAdjointDensity

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

namespace PlanarGaussianStep

/-- The normalized adjoint profile of the existing Gaussian transition.
Its parameters are taken from the actual means and Cholesky entries. -/
def adjointParabolicProfile (d : PlanarGaussianStep) (ρ : ℝ × ℝ → ℝ)
    (r : ℝ) (y z : ℝ × ℝ) : ℝ :=
  planarParabolicAdjointProfile ρ
    (fun x => (d.meanX x - x.1) / r ^ 2)
    (fun x => (d.meanY x - x.2) / r ^ 2)
    (fun x => d.lowerXX x / r)
    (fun x => d.lowerYX x / r)
    (fun x => d.lowerYY x / r) r y z

/-- The normalized formula is exactly the adjoint of the original
transition density. It does not replace that transition by a new kernel. -/
theorem integral_density_eq_adjointParabolicProfile (d : PlanarGaussianStep)
    (ρ : ℝ × ℝ → ℝ) (r : ℝ) (hr : 0 < r) (y : ℝ × ℝ) :
    (∫ x, ρ x * d.density x y) = ∫ z, d.adjointParabolicProfile ρ r y z := by
  have hmean (u v : ℝ) : u + r ^ 2 * ((v - u) / r ^ 2) = v := by
    field_simp
    <;> ring
  have hscale (u : ℝ) : r * (u / r) = u := by field_simp
  have he := planarParabolicAdjointProfile_integral ρ
    (fun x => (d.meanX x - x.1) / r ^ 2)
    (fun x => (d.meanY x - x.2) / r ^ 2)
    (fun x => d.lowerXX x / r) (fun x => d.lowerYX x / r)
    (fun x => d.lowerYY x / r) r hr y
  simpa only [hmean, hscale, density, adjointParabolicProfile] using he

end PlanarGaussianStep

namespace PlanarCoefficientField

/-- The true Euler adjoint density, expressed on a fixed Gaussian scale.
The only source assumptions are measurability and nonnegativity. -/
theorem eulerAdjointDensity_eq_normalized_profile (d : PlanarCoefficientField)
    (t h : ℝ) (hh : 0 < h) (ρ : ℝ × ℝ → ℝ)
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) (y : ℝ × ℝ) :
    d.eulerAdjointDensity t h (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) y =
      ∫ z, (d.eulerStep t h).adjointParabolicProfile ρ (Real.sqrt h) y z := by
  unfold eulerAdjointDensity
  rw [integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (hρ₀ _), smul_eq_mul]
  exact (d.eulerStep t h).integral_density_eq_adjointParabolicProfile ρ (Real.sqrt h)
    (Real.sqrt_pos.mpr hh) y

end PlanarCoefficientField
end
end LSV
