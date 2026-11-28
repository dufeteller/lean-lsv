import LSV.GaussianProfileEnvelopeCalculus
import LSV.PlanarGaussianQuadraticEnvelope

open MeasureTheory ProbabilityTheory Set
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

def planarGaussianQuadraticC3Budget (K I : ℝ) : ℝ :=
  4*((8*(1+K)*I)^2+(8*((1+K)+8*K*(8*(1+K)*I))*I)^2)

def planarGaussianEnvelopeConstant (K I : ℝ) : ℝ :=
  1+48*(|(2*Real.pi)⁻¹| * (8*I*I))*(1+planarGaussianQuadraticC3Budget K I)^3*Real.exp (1/2)

/-- C3 bounds of the whitening quadratic have degree two in the
observation point. The bounds are obtained by actual product rules; no
Gaussian derivative or polynomial representation is assumed. -/
theorem planarGaussianQuadratic_uniform_C3_bound
    (mx my a b c : (ℝ × ℝ) → ℝ) (K I : ℝ)
    (hmx : GaussianProfileC3Bound mx K) (hmy : GaussianProfileC3Bound my K)
    (hb : GaussianProfileC3Bound b K)
    (hia : GaussianProfileC3Bound (fun x => (a x)⁻¹) I)
    (hic : GaussianProfileC3Bound (fun x => (c x)⁻¹) I) :
    ∀z : ℝ × ℝ,
      GaussianProfileC3Bound
        (fun x => -planarGaussianQuadratic (mx x) (my x) (a x) (b x) (c x) z/2)
        (planarGaussianQuadraticC3Budget K I*(1+‖z‖)^2) := by
  let U := 8*(1+K)*I
  let V := 8*((1+K)+8*K*U)*I
  have hK := hmx.nonnegative
  have hI := hia.nonnegative
  have hU : 0≤U := by dsimp [U]; positivity
  have hV : 0≤V := by dsimp [V]; positivity
  intro z
  change GaussianProfileC3Bound _ ((4*(U^2+V^2))*(1+‖z‖)^2)
  let s := 1+‖z‖
  have hs : 1≤s := by dsimp [s]; linarith [norm_nonneg z]
  have hx : |z.1|≤‖z‖ := le_max_left _ _
  have hy : |z.2|≤‖z‖ := le_max_right _ _
  have hbaseX : GaussianProfileC3Bound (fun x => z.1-mx x) ((1+K)*s) := by
    apply ((GaussianProfileC3Bound.const z.1).sub hmx).mono
    dsimp [s]
    nlinarith [mul_nonneg hK (norm_nonneg z)]
  have hbaseY : GaussianProfileC3Bound (fun x => z.2-my x) ((1+K)*s) := by
    apply ((GaussianProfileC3Bound.const z.2).sub hmy).mono
    dsimp [s]
    nlinarith [mul_nonneg hK (norm_nonneg z)]
  have hu : GaussianProfileC3Bound (fun x => (z.1-mx x)/a x) (U*s) := by
    convert hbaseX.mul hia using 1
    · ext x; exact div_eq_mul_inv _ _
    · dsimp [U]; ring
  have hv : GaussianProfileC3Bound
      (fun x => (z.2-my x-b x*((z.1-mx x)/a x))/c x) (V*s) := by
    convert (hbaseY.sub (hb.mul hu)).mul hic using 1
    · ext x; exact div_eq_mul_inv _ _
    · dsimp [V]; ring
  have hh := ((hu.mul hu).add (hv.mul hv)).const_mul (-(1/2))
  convert hh using 1
  · ext x
    unfold planarGaussianQuadratic
    ring
  · norm_num
    dsimp [s]
    ring

/-- The explicit triangular kernel has a uniform polynomial-Gaussian
envelope for all true spatial derivatives through order three. Here the
inverse-pivot C3 budgets are an intermediate algebraic input; the final
wrapper derives them from compact positive pivot ranges. -/
theorem planarTriangularGaussianDensity_derivative_envelope_of_inverse_bounds
    (mx my a b c : (ℝ × ℝ) → ℝ) (K I M : ℝ)
    (hmx : GaussianProfileC3Bound mx K) (hmy : GaussianProfileC3Bound my K)
    (hb : GaussianProfileC3Bound b K)
    (hia : GaussianProfileC3Bound (fun x => (a x)⁻¹) I)
    (hic : GaussianProfileC3Bound (fun x => (c x)⁻¹) I)
    (ha : ∀x,0<a x) (hc : ∀x,0<c x) (hM : 0≤M)
    (hvalues : ∀x, |mx x|≤M ∧ |my x|≤M ∧ |a x|≤M ∧ |b x|≤M ∧ |c x|≤M) :
    ∀z x : ℝ × ℝ, ∀n : ℕ, n≤3 →
      ‖iteratedFDeriv ℝ n
        (fun y => planarTriangularGaussianDensity (mx y) (my y) (a y) (b y) (c y) z) x‖ ≤
        planarGaussianEnvelopeConstant K I*(1+‖z‖)^6*
          Real.exp (-(1/(6*(1+M)^2))*‖z‖^2) := by
  let B := planarGaussianQuadraticC3Budget K I
  have hB : 0≤B := by dsimp [B, planarGaussianQuadraticC3Budget]; positivity
  have hq := planarGaussianQuadratic_uniform_C3_bound mx my a b c K I hmx hmy hb hia hic
  let P := |(2*Real.pi)⁻¹| * (8*I*I)
  let p : (ℝ × ℝ) → ℝ := fun x => (2*Real.pi)⁻¹*(a x)⁻¹*(c x)⁻¹
  have hp : GaussianProfileC3Bound p P := by
    convert (hia.mul hic).const_mul ((2*Real.pi)⁻¹) using 1
    ext x
    dsimp [p]
    ring
  have hP : 0≤P := hp.nonnegative
  let C0 := 48*P*(1+B)^3*Real.exp (1/2)
  have hC0 : 0≤C0 := by dsimp [C0]; positivity
  intro z x n hn
  change _ ≤ (1+C0)*(1+‖z‖)^6*Real.exp (-(1/(6*(1+M)^2))*‖z‖^2)
  let s := 1+‖z‖
  have hs : 1≤s := by dsimp [s]; linarith [norm_nonneg z]
  have hs0 : 0≤s := zero_le_one.trans hs
  have hs2 : 1≤s^2 := one_le_pow₀ hs
  have he : (fun y => planarTriangularGaussianDensity (mx y) (my y) (a y) (b y) (c y) z) =
      (fun y => p y * Real.exp (-planarGaussianQuadratic (mx y) (my y) (a y) (b y) (c y) z/2)) := by
    funext y
    exact planarTriangularGaussianDensity_eq_quadratic _ _ _ _ _ (ha y) (hc y) z
  rw [he]
  have h := gaussianProfileC3_mul_exp_bound p _ P (B*s^2) hp (hq z) x n hn
  have hv := hvalues x
  have htail := planarGaussianQuadratic_exp_envelope _ _ _ _ _ M (ha x) (hc x) hM
    hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2 z
  have hpoly : (1+B*s^2)^3 ≤ (1+B)^3*s^6 := by
    have hle : 1+B*s^2 ≤ (1+B)*s^2 := by nlinarith
    have hh := pow_le_pow_left₀ (by positivity : 0≤1+B*s^2) hle 3
    exact hh.trans_eq (by ring)
  calc
    _ ≤ 48*P*(1+B*s^2)^3*Real.exp (-planarGaussianQuadratic (mx x) (my x) (a x) (b x) (c x) z/2) := h
    _ ≤ 48*P*((1+B)^3*s^6)*
        (Real.exp (1/2)*Real.exp (-(1/(6*(1+M)^2))*‖z‖^2)) := by
      gcongr
    _ = C0*s^6*Real.exp (-(1/(6*(1+M)^2))*‖z‖^2) := by dsimp [C0]; ring
    _ ≤ (1+C0)*(1+‖z‖)^6*Real.exp (-(1/(6*(1+M)^2))*‖z‖^2) := by
      dsimp [s]
      gcongr
      linarith

end
end LSV
