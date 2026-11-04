import LSV.GaussianInverseFactorBudget
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

def factorGaussianTest (lmb U : ℝ → ℝ) (t y : ℝ) : ℝ :=
  Real.exp (lmb t * U y)

/-- The spatial derivatives of the actual exponential Lyapunov test.
Only two derivatives of the test U are involved; no derivative of the
factor drift or diffusion coefficient is required. -/
theorem factorGaussianTest_spatial_derivatives
    (lmb U U₁ U₂ : ℝ → ℝ) (t y : ℝ)
    (hU : HasDerivAt U (U₁ y) y)
    (hU₁ : HasDerivAt U₁ (U₂ y) y) :
    HasDerivAt (factorGaussianTest lmb U t)
      (lmb t * U₁ y * factorGaussianTest lmb U t y) y ∧
    HasDerivAt (fun z => lmb t * U₁ z * factorGaussianTest lmb U t z)
      ((lmb t * U₂ y + (lmb t)^2 * (U₁ y)^2) * factorGaussianTest lmb U t y) y := by
  have he := (hU.const_mul (lmb t)).exp
  have he' : HasDerivAt (factorGaussianTest lmb U t)
      (lmb t * U₁ y * factorGaussianTest lmb U t y) y := by
    change HasDerivAt (fun z => Real.exp (lmb t * U z))
      (lmb t * U₁ y * Real.exp (lmb t * U y)) y
    convert he using 1 <;> ring
  refine ⟨he', ?_⟩
  convert ((hU₁.const_mul (lmb t)).mul he') using 1 <;> ring

theorem factorGaussianTest_time_derivative
    (lmb U : ℝ → ℝ) (lmb₁ t y : ℝ) (hlmb : HasDerivAt lmb lmb₁ t) :
    HasDerivAt (fun s => factorGaussianTest lmb U s y)
      (lmb₁ * U y * factorGaussianTest lmb U t y) t := by
  convert (hlmb.mul_const (U y)).exp using 1 <;>
    dsimp [factorGaussianTest] <;> ring

/-- Riccati cancellation for the factor generator. This is the pointwise
estimate used for every periodic U_R in the book, with constants uniform
in R. All inputs are primitive bounds for U_R and the coefficients. -/
theorem factorGaussianTest_generator_nonpositive
    (lmb lmb₁ U U₁ U₂ b η C ηmax : ℝ)
    (hlmb : 0 ≤ lmb)
    (hRiccati : lmb₁ = -C*lmb - 2*ηmax^2*lmb^2)
    (hgenerator : b*U₁ + η^2*U₂/2 ≤ C*U)
    (hquadratic : η^2*U₁^2 ≤ 4*ηmax^2*U) :
    lmb₁*U*Real.exp (lmb*U) +
      b*(lmb*U₁*Real.exp (lmb*U)) +
      η^2/2*((lmb*U₂+lmb^2*U₁^2)*Real.exp (lmb*U)) ≤ 0 := by
  have h₁ := mul_le_mul_of_nonneg_left hgenerator hlmb
  have h₂ := mul_le_mul_of_nonneg_left hquadratic (show 0 ≤ lmb^2/2 by positivity)
  have hcore : lmb₁*U + lmb*(b*U₁+η^2*U₂/2) + lmb^2/2*(η^2*U₁^2) ≤ 0 := by
    rw [hRiccati]
    nlinarith
  have he := mul_le_mul_of_nonneg_right hcore (Real.exp_pos (lmb*U)).le
  nlinarith

/-- The full differentiable test and its generator inequality are obtained
from one set of U and lambda data. Derivative formulae are conclusions. -/
theorem factorGaussianTest_verified
    (lmb U U₁ U₂ : ℝ → ℝ) (t y lmb₁ b η C ηmax : ℝ)
    (hU : HasDerivAt U (U₁ y) y)
    (hU₁ : HasDerivAt U₁ (U₂ y) y)
    (hlmb : HasDerivAt lmb lmb₁ t) (hlmbpos : 0 ≤ lmb t)
    (hRiccati : lmb₁ = -C*lmb t - 2*ηmax^2*(lmb t)^2)
    (hgenerator : b*U₁ y + η^2*U₂ y/2 ≤ C*U y)
    (hquadratic : η^2*(U₁ y)^2 ≤ 4*ηmax^2*U y) :
    HasDerivAt (fun s => factorGaussianTest lmb U s y)
      (lmb₁*U y*factorGaussianTest lmb U t y) t ∧
    HasDerivAt (factorGaussianTest lmb U t)
      (lmb t*U₁ y*factorGaussianTest lmb U t y) y ∧
    HasDerivAt (fun z => lmb t*U₁ z*factorGaussianTest lmb U t z)
      ((lmb t*U₂ y+(lmb t)^2*(U₁ y)^2)*factorGaussianTest lmb U t y) y ∧
    lmb₁*U y*factorGaussianTest lmb U t y +
      b*(lmb t*U₁ y*factorGaussianTest lmb U t y) +
      η^2/2*((lmb t*U₂ y+(lmb t)^2*(U₁ y)^2)*factorGaussianTest lmb U t y) ≤ 0 := by
  obtain ⟨hy,hyy⟩ := factorGaussianTest_spatial_derivatives lmb U U₁ U₂ t y hU hU₁
  exact ⟨factorGaussianTest_time_derivative lmb U lmb₁ t y hlmb, hy, hyy,
    factorGaussianTest_generator_nonpositive (lmb t) lmb₁ (U y) (U₁ y) (U₂ y)
      b η C ηmax hlmbpos hRiccati hgenerator hquadratic⟩
end
end LSV
