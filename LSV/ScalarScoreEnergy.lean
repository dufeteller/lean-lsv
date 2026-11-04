import LSV.ScalarScoreFluxCancellation
import LSV.ScalarTimeAveraging

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarScoreVelocity_smooth (a q : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) (hp : ∀ x, 0 < q x) :
    ContDiff ℝ ∞ (scalarScoreVelocity a q) :=
  (ha.div_const 2).mul (scalarScore_smooth q hq hp) |>.add
    (((contDiff_infty_iff_deriv.mp ha).2.add ha).div_const 2)

theorem scalarScoreVelocity_periodic (a q : ℝ → ℝ) (L : ℝ)
    (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
    (hap : Function.Periodic a L) (hqp : Function.Periodic q L) :
    Function.Periodic (scalarScoreVelocity a q) L := by
  have hd := derivative_periodic a (deriv a) L hap
    (fun x => (ha.differentiable (by simp) x).hasDerivAt)
  have hs := scalarScore_periodic q L hq hqp
  intro x
  dsimp [scalarScoreVelocity]
  rw [hap x,hd x,hs x]

/-- Exact identification of the book's divergence representation with the
scalar operator already used by the Fourier construction. -/
theorem scalarScoreVelocity_forward (a q : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) (hp : ∀ x, 0 < q x) :
    scalarForward a q=deriv (fun x => q x*scalarScoreVelocity a q x) := by
  have he : (fun x => q x*scalarScoreVelocity a q x)=
      (fun x => (deriv (fun y => a y*q y) x+a x*q x)/2) := by
    funext x
    have hd : deriv (fun y => a y*q y) x=deriv a x*q x+a x*deriv q x :=
      ((ha.differentiable (by simp) x).hasDerivAt.mul
        (hq.differentiable (by simp) x).hasDerivAt).deriv
    rw [hd,← scalarScore_density_identity q hp x]
    dsimp [scalarScoreVelocity]
    ring
  rw [he]
  rfl

/-- Pointwise Young estimate with only the first two derivatives of a.
The upper bound on a and any third derivative are unnecessary here. -/
theorem scalarScore_young_pointwise (amin K a a1 a2 s u : ℝ)
    (hm : 0 < amin) (ha : amin ≤ a) (hK : 0 ≤ K) (hb : |a1|+|a2| ≤ K) :
    -2*u*(a/2*u+a1/2*s+(a2+a1)/2) ≤
      -(amin/2)*u^2+(K^2/amin)*(1+s^2) := by
  have ha1 : |a1| ≤ K := by linarith [abs_nonneg a2]
  have hsum : |a2+a1| ≤ K := (abs_add_le a2 a1).trans (by linarith)
  have hs1 : a1^2 ≤ K^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) hK).mpr ha1
    simpa only [sq_abs] using hh
  have hs2 : (a2+a1)^2 ≤ K^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) hK).mpr hsum
    simpa only [sq_abs] using hh
  let e := a1/2*s+(a2+a1)/2
  have he : e^2 ≤ K^2/2*(1+s^2) := by
    have hprod := mul_le_mul_of_nonneg_right hs1 (sq_nonneg s)
    dsimp [e]
    nlinarith [sq_nonneg (a1*s-(a2+a1))]
  have hy := entropy_young (-u) e (2*amin) (by positivity)
  have hea := div_le_div_of_nonneg_right he hm.le
  have hal := mul_le_mul_of_nonneg_right ha (sq_nonneg u)
  have heq : 2*e^2/(2*amin)=e^2/amin := by field_simp
  rw [heq] at hy
  have heq2 : (K^2/2*(1+s^2))/amin=(K^2/amin)*(1+s^2)/2 := by ring
  rw [heq2] at hea
  rw [show a/2*u+a1/2*s+(a2+a1)/2=a/2*u+e by dsimp [e]; ring]
  nlinarith

/-- Uniform spatial energy inequality for the second score moment. The
constant K²/amin depends only on the original coefficient bounds. This is
not yet a time-dependent estimate until the temporal derivative is connected. -/
theorem scalarScore_spatial_energy (a q : ℝ → ℝ) (L amin K : ℝ) (hL : 0 ≤ L)
    (hm : 0 < amin) (hK : 0 ≤ K)
    (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) (hp : ∀ x, 0 < q x)
    (hap : Function.Periodic a L) (hqp : Function.Periodic q L)
    (hab : ∀ x, amin ≤ a x)
    (hder : ∀ x, |deriv a x|+|deriv (deriv a) x| ≤ K)
    (hmass : (∫ x in Icc 0 L, q x)=1) :
    (∫ x in Icc 0 L, scalarScoreSpatialRate q (scalarScoreVelocity a q) 0 x) ≤
      -(amin/2)*(∫ x in Icc 0 L, q x*(deriv (scalarScore q) x)^2)+
      (K^2/amin)*(1+∫ x in Icc 0 L, q x*(scalarScore q x)^2) := by
  let S := scalarScore q
  let F := scalarScoreVelocity a q
  have hs := scalarScore_smooth q hq hp
  have hsd := (contDiff_infty_iff_deriv.mp hs).2
  have hf := scalarScoreVelocity_smooth a q ha hq hp
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  have hc := scalarScore_spatial_rate_cancellation q F L hL hq hf hp hqp
    (scalarScoreVelocity_periodic a q L ha hq hap hqp) 0
  simp only [Nat.cast_zero,mul_zero,zero_add,one_mul,mul_one,pow_zero] at hc
  rw [hc,← integral_const_mul]
  have hpoint (x : ℝ) : -2*(q x*deriv S x*deriv F x) ≤
      -(amin/2)*(q x*(deriv S x)^2)+(K^2/amin)*(q x+q x*(S x)^2) := by
    have h := mul_le_mul_of_nonneg_left
      (scalarScore_young_pointwise amin K (a x) (deriv a x) (deriv (deriv a) x)
        (S x) (deriv S x) hm (hab x) hK (hder x)) (hp x).le
    have hd : deriv F x=a x/2*deriv S x+deriv a x/2*S x+(deriv (deriv a) x+deriv a x)/2 :=
      (scalarScoreVelocity_derivative a q ha hq hp x).deriv
    rw [hd]
    nlinarith [h]
  have hi1 := ((hq.continuous.mul hsd.continuous).mul hfd.continuous).const_mul (-2)
  have hi2 := (hq.continuous.mul (hsd.continuous.pow 2)).const_mul (-(amin/2))
  have hi3 := (hq.continuous.add (hq.continuous.mul (hs.continuous.pow 2))).const_mul (K^2/amin)
  have h2i : Integrable (fun x => -(amin/2)*(q x*(deriv (scalarScore q) x)^2))
      (volume.restrict (Icc 0 L)) := by
    simpa only [IntegrableOn,Pi.mul_apply,Pi.pow_apply] using
      (hi2.integrableOn_Icc (a := 0) (b := L) (μ := volume))
  have h3i : Integrable (fun x => (K^2/amin)*(q x+q x*(scalarScore q x)^2))
      (volume.restrict (Icc 0 L)) := by
    simpa only [IntegrableOn,Pi.add_apply,Pi.mul_apply,Pi.pow_apply] using
      (hi3.integrableOn_Icc (a := 0) (b := L) (μ := volume))
  have hsi : Integrable (fun x => q x*(scalarScore q x)^2)
      (volume.restrict (Icc 0 L)) := by
    have hfun : q * scalarScore q ^ 2 = (fun x => q x*(scalarScore q x)^2) := by
      funext x
      rfl
    have hi := ((hq.continuous.mul (hs.continuous.pow 2)).integrableOn_Icc
      (a := 0) (b := L) (μ := volume)).integrable
    rw [hfun] at hi
    exact hi
  have hh := integral_mono (μ := volume.restrict (Icc 0 L)) hi1.integrableOn_Icc (hi2.add hi3).integrableOn_Icc hpoint
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hh
  rw [integral_add (μ := volume.restrict (Icc 0 L))
      (f := fun x => -(amin/2)*(q x*(deriv (scalarScore q) x)^2))
      (g := fun x => (K^2/amin)*(q x+q x*(scalarScore q x)^2))
      h2i h3i] at hh
  simp only [integral_const_mul] at hh
  rw [integral_add (μ := volume.restrict (Icc 0 L))
      (f := q) (g := fun x => q x*(scalarScore q x)^2)
      hq.continuous.integrableOn_Icc
      hsi,hmass] at hh
  simpa only [integral_const_mul,F] using hh

/-- The superlinear dissipative term for p=2 follows from the same q's
mass and integration by parts. No bound on q(0) or min q is used. -/
theorem scalarScore_spatial_riccati (a q : ℝ → ℝ) (L amin K : ℝ) (hL : 0 ≤ L)
    (hm : 0 < amin) (hK : 0 ≤ K)
    (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) (hp : ∀ x, 0 < q x)
    (hap : Function.Periodic a L) (hqp : Function.Periodic q L)
    (hab : ∀ x, amin ≤ a x)
    (hder : ∀ x, |deriv a x|+|deriv (deriv a) x| ≤ K)
    (hmass : (∫ x in Icc 0 L, q x)=1) :
    (∫ x in Icc 0 L, scalarScoreSpatialRate q (scalarScoreVelocity a q) 0 x) ≤
      -(amin/2)*(∫ x in Icc 0 L, q x*(scalarScore q x)^2)^2+
      (K^2/amin)*(1+∫ x in Icc 0 L, q x*(scalarScore q x)^2) := by
  have he := scalarScore_spatial_energy a q L amin K hL hm hK ha hq hp hap hqp hab hder hmass
  have hc := scalarScore_fisher_coercivity q L hL hq hp hqp hmass
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ amin/2 by positivity)
  linarith

/-- Spatial score energy for every even exponent p=2n+2. This estimate,
like the second-moment estimate, uses no derivative of a beyond order two.
The lower moment is kept explicit for the later interpolation step. -/
theorem scalarScore_spatial_even_energy (a q : ℝ → ℝ) (L amin K : ℝ)
    (hL : 0 ≤ L) (hm : 0 < amin) (hK : 0 ≤ K)
    (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) (hp : ∀ x, 0 < q x)
    (hap : Function.Periodic a L) (hqp : Function.Periodic q L)
    (hab : ∀ x, amin ≤ a x)
    (hder : ∀ x, |deriv a x|+|deriv (deriv a) x| ≤ K) (n : ℕ) :
    let P : ℝ := (2*(n:ℝ)+2)*(2*(n:ℝ)+1)
    (∫ x in Icc 0 L, scalarScoreSpatialRate q (scalarScoreVelocity a q) n x) ≤
      -(P*amin/4)*(∫ x in Icc 0 L,
        q x*(scalarScore q x)^(2*n)*(deriv (scalarScore q) x)^2)+
      (P*K^2/(2*amin))*((∫ x in Icc 0 L, q x*(scalarScore q x)^(2*n))+
        ∫ x in Icc 0 L, q x*(scalarScore q x)^(2*n+2)) := by
  let S := scalarScore q
  let F := scalarScoreVelocity a q
  let P : ℝ := (2*(n:ℝ)+2)*(2*(n:ℝ)+1)
  have hs := scalarScore_smooth q hq hp
  have hsd := (contDiff_infty_iff_deriv.mp hs).2
  have hf := scalarScoreVelocity_smooth a q ha hq hp
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hw (x : ℝ) : 0 ≤ q x*S x^(2*n) :=
    mul_nonneg (hp x).le (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  have hpoint (x : ℝ) :
      -P*(q x*S x^(2*n)*deriv S x*deriv F x) ≤
      -(P*amin/4)*(q x*S x^(2*n)*(deriv S x)^2)+
      (P*K^2/(2*amin))*(q x*S x^(2*n)+q x*S x^(2*n+2)) := by
    have h := mul_le_mul_of_nonneg_left
      (scalarScore_young_pointwise amin K (a x) (deriv a x) (deriv (deriv a) x)
        (S x) (deriv S x) hm (hab x) hK (hder x))
      (mul_nonneg (div_nonneg hP (by norm_num : (0:ℝ) ≤ 2)) (hw x))
    have hd : deriv F x=a x/2*deriv S x+deriv a x/2*S x+
        (deriv (deriv a) x+deriv a x)/2 :=
      (scalarScoreVelocity_derivative a q ha hq hp x).deriv
    rw [hd]
    convert h using 1 <;> (try simp only [pow_add]) <;> ring
  have hleft : Continuous (fun x => -P*(q x*S x^(2*n)*deriv S x*deriv F x)) := by
    exact continuous_const.mul (((hq.continuous.mul (hs.continuous.pow _)).mul
      hsd.continuous).mul hfd.continuous)
  have hj : Continuous (fun x => q x*S x^(2*n)*(deriv S x)^2) :=
    (hq.continuous.mul (hs.continuous.pow _)).mul (hsd.continuous.pow 2)
  have hlo : Continuous (fun x => q x*S x^(2*n)) := hq.continuous.mul (hs.continuous.pow _)
  have hhi : Continuous (fun x => q x*S x^(2*n+2)) := hq.continuous.mul (hs.continuous.pow _)
  have hr1 : Continuous (fun x => -(P*amin/4)*(q x*S x^(2*n)*(deriv S x)^2)) :=
    hj.const_mul (-(P*amin/4))
  have hr2 : Continuous (fun x => (P*K^2/(2*amin))*(q x*S x^(2*n)+q x*S x^(2*n+2))) :=
    (hlo.add hhi).const_mul (P*K^2/(2*amin))
  have hh := integral_mono (μ := volume.restrict (Icc 0 L))
    hleft.integrableOn_Icc (hr1.add hr2).integrableOn_Icc hpoint
  change (∫ x in Icc 0 L, -P*(q x*S x^(2*n)*deriv S x*deriv F x)) ≤
    ∫ x in Icc 0 L, -(P*amin/4)*(q x*S x^(2*n)*(deriv S x)^2)+
      (P*K^2/(2*amin))*(q x*S x^(2*n)+q x*S x^(2*n+2)) at hh
  rw [integral_add hr1.integrableOn_Icc hr2.integrableOn_Icc] at hh
  simp only [integral_const_mul] at hh
  rw [integral_add hlo.integrableOn_Icc hhi.integrableOn_Icc] at hh
  have hc := scalarScore_spatial_rate_cancellation q F L hL hq hf hp hqp
    (scalarScoreVelocity_periodic a q L ha hq hap hqp) n
  change _ ≤ -(P*amin/4)*_+(P*K^2/(2*amin))*_
  rw [hc]
  exact hh

end
end LSV
