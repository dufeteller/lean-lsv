import LSV.MixedFlux
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory
open scoped ContDiff

namespace LSV

/-- Actual derivative of awp=aVp/M, with f and S written as logarithmic
scores. It makes no assertion about an integrated price flux. -/
theorem calibrated_price_derivative
    (a V p M : ℝ → ℝ) (ax Vx px Mx q qx x : ℝ)
    (hp : p x ≠ 0) (hV : V x ≠ 0) (hM : M x ≠ 0) (hq : q ≠ 0)
    (hda : HasDerivAt a ax x) (hdV : HasDerivAt V Vx x)
    (hdp : HasDerivAt p px x) (hdM : HasDerivAt M Mx x) :
    HasDerivAt (fun s => a s*V s*p s/M s)
      ((ax+a x*qx/q)*(V x*p x/M x)+
       a x*(V x*p x/M x)*(px/p x-qx/q+Vx/V x-Mx/M x)) x := by
  convert ((hda.mul hdV).mul hdp).div hdM hM using 1
  simp only [Pi.mul_apply]
  field_simp
  <;> ring

/-- Pure price entropy flux from actual coefficient derivatives and IBP.
There is no assumed price-flux equality. The logarithmic moment derivative
Mx/M is identified with m+n by conditional_log_moment_derivative when
M is the conditional moment. -/
theorem price_entropy_flux
    (p px q qx a ax V Vx M Mx Pxx : ℝ → ℝ) (L c : ℝ)
    (hpp : ∀ x, 0 < p x) (hqp : ∀ x, 0 < q x)
    (hVp : ∀ x, 0 < V x) (hMp : ∀ x, 0 < M x)
    (hppd : Function.Periodic p L) (hqpd : Function.Periodic q L)
    (hapd : Function.Periodic a L) (hVpd : Function.Periodic V L)
    (hMpd : Function.Periodic M L)
    (hdp : ∀ x, HasDerivAt p (px x) x)
    (hdq : ∀ x, HasDerivAt q (qx x) x)
    (hda : ∀ x, HasDerivAt a (ax x) x)
    (hdV : ∀ x, HasDerivAt V (Vx x) x)
    (hdM : ∀ x, HasDerivAt M (Mx x) x)
    (hcpx : Continuous px) (hcqx : Continuous qx) (hcax : Continuous ax)
    (hcVx : Continuous Vx) (hcMx : Continuous Mx) (hcPxx : Continuous Pxx)
    (hddP : ∀ x, HasDerivAt
      (fun s => (ax s+a s*qx s/q s)*(V s*p s/M s)+
        a s*(V s*p s/M s)*(px s/p s-qx s/q s+Vx s/V s-Mx s/M s)) (Pxx x) x) :
    (∫ x in c..c+L, Real.log (p x/q x)*
      ((Pxx x + ((ax x+a x*qx x/q x)*(V x*p x/M x)+
        a x*(V x*p x/M x)*(px x/p x-qx x/q x+Vx x/V x-Mx x/M x)))/2)) =
    -(1/2:ℝ)*(∫ x in c..c+L, (px x/p x-qx x/q x)*
      ((ax x+a x+a x*qx x/q x)*(V x*p x/M x)+
        a x*(V x*p x/M x)*(px x/p x-qx x/q x+Vx x/V x-Mx x/M x))) := by
  let P := fun x => a x*V x*p x/M x
  let Px := fun x => (ax x+a x*qx x/q x)*(V x*p x/M x)+
    a x*(V x*p x/M x)*(px x/p x-qx x/q x+Vx x/V x-Mx x/M x)
  let z := fun x => Real.log (p x/q x)
  let f := fun x => px x/p x-qx x/q x
  have hcp : Continuous p := continuous_iff_continuousAt.mpr (fun x => (hdp x).continuousAt)
  have hcq : Continuous q := continuous_iff_continuousAt.mpr (fun x => (hdq x).continuousAt)
  have hca : Continuous a := continuous_iff_continuousAt.mpr (fun x => (hda x).continuousAt)
  have hcV : Continuous V := continuous_iff_continuousAt.mpr (fun x => (hdV x).continuousAt)
  have hcM : Continuous M := continuous_iff_continuousAt.mpr (fun x => (hdM x).continuousAt)
  have hcf : Continuous f :=
    (hcpx.div hcp (fun x => ne_of_gt (hpp x))).sub (hcqx.div hcq (fun x => ne_of_gt (hqp x)))
  have hcPx : Continuous Px := by
    dsimp [Px]
    exact ((hcax.add ((hca.mul hcqx).div hcq (fun x => ne_of_gt (hqp x)))).mul
      ((hcV.mul hcp).div hcM (fun x => ne_of_gt (hMp x)))).add
      ((hca.mul ((hcV.mul hcp).div hcM (fun x => ne_of_gt (hMp x)))).mul
        (((hcpx.div hcp (fun x => ne_of_gt (hpp x))).sub
          (hcqx.div hcq (fun x => ne_of_gt (hqp x)))).add
          (hcVx.div hcV (fun x => ne_of_gt (hVp x))) |>.sub
          (hcMx.div hcM (fun x => ne_of_gt (hMp x)))))
  have hdP : ∀ x, HasDerivAt P (Px x) x := fun x =>
    calibrated_price_derivative a V p M (ax x) (Vx x) (px x) (Mx x) (q x) (qx x) x
      (ne_of_gt (hpp x)) (ne_of_gt (hVp x)) (ne_of_gt (hMp x)) (ne_of_gt (hqp x))
      (hda x) (hdV x) (hdp x) (hdM x)
  have hdz : ∀ x, HasDerivAt z (f x) x := fun x =>
    log_quotient_derivative p q (px x) (qx x) x (hdp x) (hdq x) (hpp x) (hqp x)
  have hpz : Function.Periodic z L := by intro x; dsimp [z]; rw [hppd x,hqpd x]
  have hpP : Function.Periodic P L := by
    intro x
    dsimp [P]
    rw [hapd x,hVpd x,hppd x,hMpd x]
  have hpPx := derivative_periodic P Px L hpP hdP
  have hi := price_flux_integration_by_parts z f P Px Pxx L c
    hpz hpP hpPx hdz hdP hddP hcf hcPx hcPxx
  change (∫ x in c..c+L, z x*((Pxx x+Px x)/2)) = _
  rw [hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp [f,Px,P]
  ring

/-- Smooth version: all derivative and continuity premises of the price
flux theorem are now discharged. Only smoothness, positivity and periodicity
of the original one-dimensional slices remain. -/
theorem price_entropy_flux_smooth
    (p q a V M : ℝ → ℝ) (L c : ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (ha : ContDiff ℝ ∞ a)
    (hV : ContDiff ℝ ∞ V) (hM : ContDiff ℝ ∞ M)
    (hpp : ∀ x, 0 < p x) (hqp : ∀ x, 0 < q x)
    (hVp : ∀ x, 0 < V x) (hMp : ∀ x, 0 < M x)
    (hppd : Function.Periodic p L) (hqpd : Function.Periodic q L)
    (hapd : Function.Periodic a L) (hVpd : Function.Periodic V L)
    (hMpd : Function.Periodic M L) :
    (∫ x in c..c+L, Real.log (p x/q x)*
      ((deriv (deriv (fun s => a s*V s*p s/M s)) x+
        deriv (fun s => a s*V s*p s/M s) x)/2)) =
    -(1/2:ℝ)*(∫ x in c..c+L, (deriv p x/p x-deriv q x/q x)*
      ((deriv a x+a x+a x*deriv q x/q x)*(V x*p x/M x)+
        a x*(V x*p x/M x)*(deriv p x/p x-deriv q x/q x+
          deriv V x/V x-deriv M x/M x))) := by
  let P := fun s => a s*V s*p s/M s
  let Px := fun s => (deriv a s+a s*deriv q s/q s)*(V s*p s/M s)+
    a s*(V s*p s/M s)*(deriv p s/p s-deriv q s/q s+deriv V s/V s-deriv M s/M s)
  have hd (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
      HasDerivAt f (deriv f x) x := (hf.differentiable (by simp) x).hasDerivAt
  have hP : ContDiff ℝ ∞ P := ((ha.mul hV).mul hp).div hM (fun x => ne_of_gt (hMp x))
  have hPd : ContDiff ℝ ∞ (deriv P) := (contDiff_infty_iff_deriv.mp hP).2
  have he : deriv P = Px := by
    funext x
    exact (calibrated_price_derivative a V p M (deriv a x) (deriv V x)
      (deriv p x) (deriv M x) (q x) (deriv q x) x
      (ne_of_gt (hpp x)) (ne_of_gt (hVp x)) (ne_of_gt (hMp x)) (ne_of_gt (hqp x))
      (hd a ha x) (hd V hV x) (hd p hp x) (hd M hM x)).deriv
  have hdd : ∀ x, HasDerivAt Px (deriv (deriv P) x) x := by
    rw [← he]
    exact hd (deriv P) hPd
  have hi := price_entropy_flux p (deriv p) q (deriv q) a (deriv a) V (deriv V)
    M (deriv M) (deriv (deriv P)) L c hpp hqp hVp hMp hppd hqpd hapd hVpd hMpd
    (hd p hp) (hd q hq) (hd a ha) (hd V hV) (hd M hM)
    (hp.continuous_deriv (by simp)) (hq.continuous_deriv (by simp))
    (ha.continuous_deriv (by simp)) (hV.continuous_deriv (by simp))
    (hM.continuous_deriv (by simp)) (hPd.continuous_deriv (by simp)) hdd
  change (∫ x in c..c+L, Real.log (p x/q x)*
    ((deriv (deriv P) x+deriv P x)/2)) = _
  simpa only [he] using hi

end LSV
