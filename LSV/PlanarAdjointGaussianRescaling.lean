import LSV.PlanarGaussianKernelDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Exact parabolic rescaling of a one-dimensional Gaussian density.
The scale `a` may vanish: no nondegeneracy beyond `r > 0` is used. -/
theorem gaussianPDFReal_parabolic_rescale (x z b a r : ℝ) (hr : 0 < r) :
    gaussianPDFReal (x + r ^ 2 * b) ((r * a) ^ 2).toNNReal (x + r * z) =
      r⁻¹ * gaussianPDFReal (r * b) (a ^ 2).toNNReal z := by
  have hshift : x + r * z = r * z + x := by ring
  rw [hshift, gaussianPDFReal_add]
  have hmean : x + r ^ 2 * b - x = r ^ 2 * b := by ring
  rw [hmean, gaussianPDFReal_mul hr.ne']
  have hvariance :
      NNReal.mk (r ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg r)) * ((r * a) ^ 2).toNNReal =
        (a ^ 2).toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg _)]
    field_simp
  rw [hvariance, abs_of_pos (inv_pos.mpr hr)]
  congr 2
  field_simp

/-- The actual triangular density rescales in both coordinates. This
retains the off-diagonal entry and the drift of each coordinate. -/
theorem planarTriangularGaussianDensity_parabolic_rescale
    (x z : ℝ × ℝ) (bx byy a b c r : ℝ) (hr : 0 < r) :
    planarTriangularGaussianDensity (x.1 + r ^ 2 * bx) (x.2 + r ^ 2 * byy)
      (r * a) (r * b) (r * c) (x.1 + r * z.1, x.2 + r * z.2) =
      (r ^ 2)⁻¹ * planarTriangularGaussianDensity (r * bx) (r * byy) a b c z := by
  unfold planarTriangularGaussianDensity
  simp only
  rw [gaussianPDFReal_parabolic_rescale x.1 z.1 bx a r hr]
  have hratio : (x.1 + r * z.1 - (x.1 + r ^ 2 * bx)) / (r * a) =
      (z.1 - r * bx) / a := by
    by_cases ha : a = 0
    · simp [ha]
    · field_simp
      <;> ring
  rw [hratio]
  have hmean : x.2 + r ^ 2 * byy + r * b * ((z.1 - r * bx) / a) =
      x.2 + r * (r * byy + b * ((z.1 - r * bx) / a)) := by ring
  rw [hmean]
  have hsecond := gaussianPDFReal_parabolic_rescale x.2 z.2
    ((r * byy + b * ((z.1 - r * bx) / a)) / r) c r hr
  have hm : r ^ 2 * ((r * byy + b * ((z.1 - r * bx) / a)) / r) =
      r * (r * byy + b * ((z.1 - r * bx) / a)) := by field_simp
  rw [hm] at hsecond
  rw [hsecond]
  have hm' : r * ((r * byy + b * ((z.1 - r * bx) / a)) / r) =
      r * byy + b * ((z.1 - r * bx) / a) := by field_simp
  rw [hm']
  ring

/-- Exact two-dimensional change of variables for the adjoint scaling.
As with the Haar integral identities, this remains valid for totalized
Bochner integrals without an additional integrability assumption. -/
theorem planar_integral_comp_sub_smul (f : ℝ × ℝ → ℝ)
    (y : ℝ × ℝ) (r : ℝ) (hr : 0 < r) :
    (∫ z, f (y - r • z)) = (r ^ 2)⁻¹ * ∫ x, f x := by
  have hs := Measure.integral_comp_smul volume (fun z : ℝ × ℝ => f (y - z)) r
  rw [integral_sub_left_eq_self f volume y] at hs
  simpa [Module.finrank_prod, Module.finrank_self,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r)), smul_eq_mul] using hs

/-- Source points in the normalized adjoint integral. -/
def planarAdjointSourcePoint (y z : ℝ × ℝ) (r : ℝ) : ℝ × ℝ := y - r • z

/-- The actual triangular Euler integrand after parabolic rescaling.
Only the spatial argument is shifted; the drift and covariance data stay
the same functions, including their off-diagonal entry. -/
def planarParabolicAdjointProfile (ρ bx byy a b c : ℝ × ℝ → ℝ)
    (r : ℝ) (y z : ℝ × ℝ) : ℝ :=
  let x := planarAdjointSourcePoint y z r
  ρ x * planarTriangularGaussianDensity (r * bx x) (r * byy x) (a x) (b x) (c x) z

/-- The inverse Jacobian in the Gaussian density cancels exactly with
the two-dimensional volume Jacobian. This is the true adjoint integral,
not a weak expansion against a smooth test function. -/
theorem planarParabolicAdjointProfile_integral
    (ρ bx byy a b c : ℝ × ℝ → ℝ) (r : ℝ) (hr : 0 < r) (y : ℝ × ℝ) :
    (∫ x, ρ x * planarTriangularGaussianDensity
      (x.1 + r ^ 2 * bx x) (x.2 + r ^ 2 * byy x)
      (r * a x) (r * b x) (r * c x) y) =
      ∫ z, planarParabolicAdjointProfile ρ bx byy a b c r y z := by
  let f : ℝ × ℝ → ℝ := fun x => ρ x * planarTriangularGaussianDensity
    (x.1 + r ^ 2 * bx x) (x.2 + r ^ 2 * byy x)
    (r * a x) (r * b x) (r * c x) y
  have he (z : ℝ × ℝ) : f (y - r • z) =
      (r ^ 2)⁻¹ * planarParabolicAdjointProfile ρ bx byy a b c r y z := by
    let x := y - r • z
    have hy : (x.1 + r * z.1, x.2 + r * z.2) = y := by
      ext <;> simp [x] <;> ring
    have hd := planarTriangularGaussianDensity_parabolic_rescale x z
      (bx x) (byy x) (a x) (b x) (c x) r hr
    rw [hy] at hd
    change ρ x * _ = (r ^ 2)⁻¹ * (ρ x *
      planarTriangularGaussianDensity (r * bx x) (r * byy x) (a x) (b x) (c x) z)
    rw [hd]
    ring
  have hi := planar_integral_comp_sub_smul f y r hr
  simp_rw [he] at hi
  rw [integral_const_mul] at hi
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hr.ne')) hi).symm

end
end LSV
