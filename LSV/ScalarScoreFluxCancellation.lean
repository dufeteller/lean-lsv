import LSV.ScalarScoreCoercivity

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Spatial expression for the rate of an even score moment. Identifying
this expression with the time derivative still requires the scalar PDE and
a temporal Leibniz rule; the definition itself asserts neither. -/
def scalarScoreSpatialRate (q F : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  deriv (fun y => q y*F y) x*(scalarScore q x)^(2*n+2)+
  q x*(2*(n:ℝ)+2)*(scalarScore q x)^(2*n+1)*
    (deriv (deriv F) x+deriv (scalarScore q) x*F x+scalarScore q x*deriv F x)

/-- The two periodic integrations by parts combined into a single exact
periodic derivative. In particular no third derivative of the price
coefficient occurs in the resulting integral. -/
theorem scalarScore_spatial_rate_cancellation (q F : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hq : ContDiff ℝ ∞ q) (hF : ContDiff ℝ ∞ F) (hp : ∀ x, 0 < q x)
    (hqp : Function.Periodic q L) (hFp : Function.Periodic F L) (n : ℕ) :
    (∫ x in Icc 0 L, scalarScoreSpatialRate q F n x)=
      -((2*(n:ℝ)+2)*(2*(n:ℝ)+1))*
      (∫ x in Icc 0 L, q x*(scalarScore q x)^(2*n)*deriv (scalarScore q) x*deriv F x) := by
  let S := scalarScore q
  let P : ℝ := (2*(n:ℝ)+2)*(2*(n:ℝ)+1)
  let G : ℝ → ℝ := fun x =>
    (q x*F x)*S x^(2*n+2)+q x*(2*(n:ℝ)+2)*S x^(2*n+1)*deriv F x
  let R : ℝ → ℝ := fun x => scalarScoreSpatialRate q F n x+
    P*(q x*S x^(2*n)*deriv S x*deriv F x)
  have hS : ContDiff ℝ ∞ S := scalarScore_smooth q hq hp
  have hSp : Function.Periodic S L := scalarScore_periodic q L hq hqp
  have hFd := (contDiff_infty_iff_deriv.mp hF).2
  have hFp' := derivative_periodic F (deriv F) L hFp
    (fun x => (hF.differentiable (by simp) x).hasDerivAt)
  have hGp : Function.Periodic G L := by
    intro x
    dsimp [G]
    rw [hqp x,hFp x,hSp x,hFp' x]
  have hd (x : ℝ) : HasDerivAt G (R x) x := by
    have dq := (hq.differentiable (by simp) x).hasDerivAt
    have dF := (hF.differentiable (by simp) x).hasDerivAt
    have dS := (hS.differentiable (by simp) x).hasDerivAt
    have dFd := (hFd.differentiable (by simp) x).hasDerivAt
    have h1 := ((dq.mul dF).mul (dS.pow (2*n+2))).add
      (((dq.mul_const (2*(n:ℝ)+2)).mul (dS.pow (2*n+1))).mul dFd)
    convert h1 using 1
    dsimp [G,R,scalarScoreSpatialRate,P]
    rw [show deriv (fun y => q y*F y) x=deriv q x*F x+q x*deriv F x from
      (dq.mul dF).deriv, ← scalarScore_density_identity q hp x]
    change _ = _
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      show 2*n+2-1=2*n+1 by omega,show 2*n+1-1=2*n by omega]
    change _ = _
    simp only [S]
    rw [show 2*n+2=(2*n+1)+1 by omega,pow_succ,
      show 2*n+1=(2*n)+1 by omega,pow_succ]
    ring
  have hR : Continuous R := by
    have hSd := (contDiff_infty_iff_deriv.mp hS).2.continuous
    have hFd2 := (contDiff_infty_iff_deriv.mp hFd).2.continuous
    have hqFd := (contDiff_infty_iff_deriv.mp (hq.mul hF)).2.continuous
    exact (hqFd.mul (hS.continuous.pow _)).add
      (((hq.continuous.mul continuous_const).mul (hS.continuous.pow _)).mul
        ((hFd2.add (hSd.mul hF.continuous)).add (hS.continuous.mul hFd.continuous))) |>.add
          (continuous_const.mul (((hq.continuous.mul (hS.continuous.pow _)).mul hSd).mul hFd.continuous))
  have hz := integral_periodic_derivative G R L 0 hGp hd hR
  simp only [zero_add,intervalIntegral.integral_of_le hL,← integral_Icc_eq_integral_Ioc] at hz
  have hD : Continuous (fun x => q x*S x^(2*n)*deriv S x*deriv F x) :=
    ((hq.continuous.mul (hS.continuous.pow _)).mul
      (contDiff_infty_iff_deriv.mp hS).2.continuous).mul hFd.continuous
  have hrate : Continuous (scalarScoreSpatialRate q F n) := by
    have he : scalarScoreSpatialRate q F n=(fun x => R x-P*(q x*S x^(2*n)*deriv S x*deriv F x)) := by
      funext x; dsimp [R]; ring
    rw [he]
    exact hR.sub (continuous_const.mul hD)
  change (∫ x in Icc 0 L, scalarScoreSpatialRate q F n x+P*(q x*S x^(2*n)*deriv S x*deriv F x))=0 at hz
  rw [integral_add hrate.integrableOn_Icc (hD.const_mul P).integrableOn_Icc,integral_const_mul] at hz
  change _ = -P*(∫ x in Icc 0 L, q x*S x^(2*n)*deriv S x*deriv F x)
  linarith

/-- The transport velocity of the scalar Fokker--Planck equation. -/
def scalarScoreVelocity (a q : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x/2*scalarScore q x+(deriv a x+a x)/2

theorem scalarScoreVelocity_derivative (a q : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) (hp : ∀ x, 0 < q x) (x : ℝ) :
    HasDerivAt (scalarScoreVelocity a q)
      (a x/2*deriv (scalarScore q) x+deriv a x/2*scalarScore q x+
        (deriv (deriv a) x+deriv a x)/2) x := by
  have da := (ha.differentiable (by simp) x).hasDerivAt
  have dda := ((contDiff_infty_iff_deriv.mp ha).2.differentiable (by simp) x).hasDerivAt
  have ds := ((scalarScore_smooth q hq hp).differentiable (by simp) x).hasDerivAt
  convert ((da.div_const 2).mul ds).add ((dda.add da).div_const 2) using 1
  · rfl
  · ring

end
end LSV
