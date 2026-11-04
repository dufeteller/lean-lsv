import LSV.Centering

/-!
# Static conditional entropy: algebraic layer

Reference: book v0.21, chapters/05-entropy.tex, eq:conditional-derivatives
and prop:entropy. The variance may depend on x. No time derivative is used.

This file does NOT prove periodic integration by parts, differentiation under
the conditional integral, or the entropy chain rule for a PDE solution.
The three integrated flux formulas below are explicit premises, not axioms.
-/

open MeasureTheory

namespace LSV

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- At a fixed x, μ represents the tilted probability law w u dy.
The centred price expansion is valid also when L = ∂x log V is nonzero. -/
theorem price_covariance_pointwise (f L m n : ℝ) :
    f * (f + L - m - n) =
      (f - m)^2 + (f - m) * (L - n) +
        m * (f - m) + m * (L - n) := by
  ring

/-- Conditional cancellation for genuine Bochner integrals.
Smoothness and positivity on the fixed torus imply the listed integrability
hypotheses; that implication is not formalised here. -/
theorem price_covariance_integral [IsProbabilityMeasure μ]
    (f L : Ω → ℝ) (m n : ℝ)
    (hf : Integrable f μ) (hL : Integrable L μ)
    (hff : Integrable (fun y => (f y - m)^2) μ)
    (hfL : Integrable (fun y => (f y - m) * (L y - n)) μ)
    (hm : (∫ y, f y ∂μ) = m) (hn : (∫ y, L y ∂μ) = n) :
    (∫ y, f y * (f y + L y - m - n) ∂μ) =
      (∫ y, (f y - m)^2 ∂μ) +
      (∫ y, (f y - m) * (L y - n) ∂μ) := by
  have hfm : Integrable (fun y => f y - m) μ := hf.sub (integrable_const m)
  have hLn : Integrable (fun y => L y - n) μ := hL.sub (integrable_const n)
  have hsum : Integrable (fun y => (f y - m)^2 + (f y - m)*(L y - n)) μ :=
    hff.add hfL
  have hsum2 : Integrable (fun y => (f y - m)^2 +
      (f y - m)*(L y - n) + m*(f y - m)) μ := hsum.add (hfm.const_mul m)
  have hzF : (∫ y, f y - m ∂μ) = 0 := by
    rw [integral_sub hf (integrable_const m), hm]
    simp
  have hzL : (∫ y, L y - n ∂μ) = 0 := by
    rw [integral_sub hL (integrable_const n), hn]
    simp
  calc
    _ = ∫ y, ((f y - m)^2 + (f y - m) * (L y - n)) +
        m * (f y - m) + m * (L y - n) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact price_covariance_pointwise (f y) (L y) m n
    _ = _ := by
      rw [integral_add hsum2 (hLn.const_mul m),
        integral_add hsum (hfm.const_mul m), integral_add hff hfL,
        integral_const_mul, integral_const_mul, hzF, hzL]
      ring

/-- Expanding ∂x(awp)+awp uses ∂x log M=m+n, not m alone. -/
theorem price_flux_expansion (a ax S w p f L m n : ℝ) :
    - (1 / 2 : ℝ) * ((ax + a + a * S) * w * p +
        a * w * p * (f + L - m - n)) * f =
      - (1 / 2 : ℝ) * a * w * p * (f * (f + L - m - n)) -
        (1 / 2 : ℝ) * (ax + a + a * S) * w * p * f := by
  ring

/-- Removing m from the mixed flux only needs its y-derivative integral to
vanish. The periodic-calculus proof of that premise is a separate task. -/
theorem mixed_flux_centering (f j : Ω → ℝ) (m : ℝ)
    (hfj : Integrable (fun y => f y * j y) μ)
    (hj : Integrable j μ) (hzero : (∫ y, j y ∂μ) = 0) :
    (∫ y, (f y - m) * j y ∂μ) = ∫ y, f y * j y ∂μ := by
  calc
    _ = ∫ y, f y * j y - m * j y ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = _ := by
      rw [integral_sub hfj (hj.const_mul m), integral_const_mul, hzero]
      ring

/-- Pointwise quadratic/remainder decomposition, with C representing
sqrt(aw)(L-n). This retains the price-dependent-variance covariance. -/
theorem entropy_integrand_identity (A B ρ k d C : ℝ) :
    -(1 / 2 : ℝ) * A^2 - (1 / 2 : ℝ) * B^2 + B*d -
      A*(ρ*B+k) - (1 / 2 : ℝ)*A*C =
    -(1 / 2 : ℝ)*(A^2+2*ρ*A*B+B^2) +
      (-A*k+B*d) - (1 / 2 : ℝ)*A*C := by
  ring

/-- Uniform correlation bound, with the same α=1-ρ* as in the book. -/
theorem correlation_coercivity_uniform (ρ ρstar A B : ℝ)
    (hρ : |ρ| ≤ ρstar) :
    (1-ρstar)*(A^2+B^2) ≤ A^2+2*ρ*A*B+B^2 := by
  have hbase := correlation_coercivity ρ A B
  have hcost : 0 ≤ (ρstar-|ρ|)*(A^2+B^2) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith

/-- Integrated coercivity for actual fields under a measure (in the book,
the measure is p dx dy). No pointwise lower bound on a or w is used here. -/
theorem integrated_correlation_coercivity
    (A B ρ : Ω → ℝ) (ρstar : ℝ)
    (hρ : ∀ᵐ y ∂μ, |ρ y| ≤ ρstar)
    (hD : Integrable (fun y => (A y)^2+(B y)^2) μ)
    (hQ : Integrable (fun y => (A y)^2+2*ρ y*A y*B y+(B y)^2) μ) :
    (1-ρstar)*(∫ y, (A y)^2+(B y)^2 ∂μ) ≤
      ∫ y, (A y)^2+2*ρ y*A y*B y+(B y)^2 ∂μ := by
  have hi := integral_mono_ae (hD.const_mul (1-ρstar)) hQ
    (hρ.mono (fun y hy => correlation_coercivity_uniform (ρ y) ρstar (A y) (B y) hy))
  rw [integral_const_mul] at hi
  exact hi

/-- The integrated identity AFTER the three flux calculations.
Q=∫p(A²+2ρAB+B²), R=∫p(-Ak+Bd), Jm=∫𝓑m,
Cx=∫awp(f-m)(L-n). No flux formula is silently discharged. -/
theorem entropy_flux_assembly
    (Ix Iy Ixy Dx Dy Cross R Jm Cx : ℝ)
    (hx : Ix = -Dx/2 - Jm/2 - Cx/2)
    (hy : Iy = -Dy/2 + R)
    (hxy : Ixy = -Cross) :
    Ix + Iy + Ixy = -(Dx + 2*Cross + Dy)/2 + R - Jm/2 - Cx/2 := by
  rw [hx, hy, hxy]
  ring

/-- First Young cost in the book, proved from a nonnegative square. -/
theorem entropy_young (x y α : ℝ) (hα : 0 < α) :
    x*y ≤ α*x^2/8 + 2*y^2/α := by
  have hn : 0 ≤ α*(α*x^2/8 + 2*y^2/α) - α*(x*y) := by
    have he : α*(α*x^2/8 + 2*y^2/α) - α*(x*y) =
        (α*x-4*y)^2/8 := by
      field_simp
      <;> ring
    rw [he]
    positivity
  nlinarith

/-- The half-sized Young costs for the marginal and covariance remainders. -/
theorem entropy_young_half (x y α : ℝ) (hα : 0 < α) :
    x*y/2 ≤ α*x^2/8 + y^2/(2*α) := by
  have hn : 0 ≤ α*(α*x^2/8 + y^2/(2*α)) - α*(x*y/2) := by
    have he : α*(α*x^2/8 + y^2/(2*α)) - α*(x*y/2) =
        (α*x-2*y)^2/8 := by
      field_simp
      <;> ring
    rw [he]
    positivity
  nlinarith

/-- Cauchy--Schwarz in squared form implies the first Young remainder bound. -/
theorem remainder_bound_of_square
    (R D H α : ℝ) (hD : 0 ≤ D) (hH : 0 ≤ H) (hα : 0 < α)
    (hR : R^2 ≤ D*H) : R ≤ α*D/8 + 2*H/α := by
  have hcost : 0 ≤ α*D/8 + 2*H/α := by positivity
  have he : (α*D/8 + 2*H/α)^2 - D*H =
      (α*D/8 - 2*H/α)^2 := by
    field_simp
    <;> ring
  have hsq := sq_nonneg (α*D/8 - 2*H/α)
  nlinarith

/-- Half-sized remainder bound, used twice in the entropy argument. -/
theorem half_remainder_bound_of_square
    (R D H α : ℝ) (hD : 0 ≤ D) (hH : 0 ≤ H) (hα : 0 < α)
    (hR : R^2 ≤ D*H) : R/2 ≤ α*D/8 + H/(2*α) := by
  have hr := remainder_bound_of_square R D H (2*α) (by positivity)
    hH (by positivity) hR
  have he : (2*α)*D/8 + 2*H/(2*α) =
      2*(α*D/8 + H/(2*α)) := by
    field_simp
  rw [he] at hr
  linarith

/-- Final bookkeeping in prop:entropy. The three Young estimates and
coercivity are explicit inputs; this theorem is not their analytic proof. -/
theorem entropy_bound_of_estimates
    (E D H J Hx α R Jm Cx Q : ℝ) (hα : 0 < α)
    (hid : E = -Q/2 + R - Jm/2 - Cx/2)
    (hq : α*D ≤ Q)
    (hr : R ≤ α*D/8 + 2*H/α)
    (hj : -Jm/2 ≤ α*D/8 + J/(2*α))
    (hc : -Cx/2 ≤ α*D/8 + Hx/(2*α)) :
    E + α*D/8 ≤ (2*H + J/2 + Hx/2)/α := by
  have halpha : α ≠ 0 := ne_of_gt hα
  have hsource : (2*H + J/2 + Hx/2)/α =
      2*H/α + J/(2*α) + Hx/(2*α) := by
    field_simp
  rw [hsource]
  linarith

/-- Entropy estimate using squared Cauchy--Schwarz bounds, including Hx.
The static flux identity and integrated coercivity remain explicit premises. -/
theorem entropy_bound_of_square_bounds
    (E D H J Hx α R Jm Cx Q : ℝ)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hJ : 0 ≤ J) (hHx : 0 ≤ Hx)
    (hα : 0 < α)
    (hid : E = -Q/2 + R - Jm/2 - Cx/2)
    (hq : α*D ≤ Q)
    (hr : R^2 ≤ D*H) (hj : Jm^2 ≤ D*J) (hc : Cx^2 ≤ D*Hx) :
    E + α*D/8 ≤ (2*H + J/2 + Hx/2)/α := by
  apply entropy_bound_of_estimates E D H J Hx α R Jm Cx Q hα hid hq
  · exact remainder_bound_of_square R D H α hD hH hα hr
  · have hneg : (-Jm)^2 ≤ D*J := by nlinarith
    have hb := half_remainder_bound_of_square (-Jm) D J α hD hJ hα hneg
    linarith
  · have hneg : (-Cx)^2 ≤ D*Hx := by nlinarith
    have hb := half_remainder_bound_of_square (-Cx) D Hx α hD hHx hα hneg
    linarith

/-- The improved α/4 coefficient when the covariance term is absent.
The analytic implication 'V independent of x implies Cx=0' is not assumed
proved by this scalar statement. -/
theorem entropy_bound_without_covariance
    (E D H J α R Jm Q : ℝ)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hJ : 0 ≤ J) (hα : 0 < α)
    (hid : E = -Q/2 + R - Jm/2) (hq : α*D ≤ Q)
    (hr : R^2 ≤ D*H) (hj : Jm^2 ≤ D*J) :
    E + α*D/4 ≤ (2*H+J/2)/α := by
  have hR := remainder_bound_of_square R D H α hD hH hα hr
  have hneg : (-Jm)^2 ≤ D*J := by nlinarith
  have hJm := half_remainder_bound_of_square (-Jm) D J α hD hJ hα hneg
  have hsource : (2*H+J/2)/α = 2*H/α+J/(2*α) := by field_simp
  rw [hsource]
  linarith

end LSV
