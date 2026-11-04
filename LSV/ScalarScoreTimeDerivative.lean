import LSV.ScalarScoreEnergy
import LSV.LocalCompactLeibniz
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open MeasureTheory Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem smooth_mixed_partials_commute (q : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (z : ℝ × ℝ) :
    partialX (partialY q) z=partialY (partialX q) z := by
  have hd := (hq.fderiv_right (show (∞:ℕ∞ω)+1≤∞ by simp)).differentiable (by simp) z
  have hx := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0,1) : ℝ × ℝ) z)
  have hy := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1,0) : ℝ × ℝ) z)
  change fderiv ℝ (fun w => fderiv ℝ q w (0,1)) z (1,0)=
    fderiv ℝ (fun w => fderiv ℝ q w (1,0)) z (0,1)
  rw [hx.fderiv,hy.fderiv]
  simpa using (hq.contDiffAt.isSymmSndFDerivAt (by simp)) (1,0) (0,1)

/-- Actual score in (time,price) coordinates. -/
def scalarTimeScore (q : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := partialY q z/q z

/-- Quotient-rule expression for the time derivative of the score. -/
def scalarTimeScoreDerivative (q : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (partialY (partialX q) z*q z-partialY q z*partialX q z)/(q z)^2

theorem scalarTimeScore_slice (q : ℝ × ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (t x : ℝ) :
    scalarTimeScore q (t,x)=scalarScore (fun y => q (t,y)) x := by
  rw [scalarTimeScore,scalarScore,(smooth_slice_derivative_y q hq t x).deriv]

theorem scalarTimeScore_hasDerivAt (q : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (t x : ℝ) (hp : q (t,x)≠0) :
    HasDerivAt (fun s => scalarTimeScore q (s,x)) (scalarTimeScoreDerivative q (t,x)) t := by
  have hd := (smooth_slice_derivative_x (partialY q) (smooth_partialY q hq) t x).div
    (smooth_slice_derivative_x q hq t x) hp
  simpa only [scalarTimeScore,scalarTimeScoreDerivative,Pi.div_apply,
    smooth_mixed_partials_commute q hq] using! hd

def scalarEvenScoreMoment (q : ℝ × ℝ → ℝ) (L : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x in Icc 0 L, q (t,x)*(scalarTimeScore q (t,x))^(2*n+2)

def scalarEvenScoreTimeIntegrand (q : ℝ × ℝ → ℝ) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  partialX q z*(scalarTimeScore q z)^(2*n+2)+
  q z*(2*(n:ℝ)+2)*(scalarTimeScore q z)^(2*n+1)*scalarTimeScoreDerivative q z

/-- Differentiation of the actual score moment on an interior time slice.
Positivity is only required on the original compact time cylinder. -/
theorem scalarEvenScoreMoment_hasDerivAt_raw (q : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (L T t : ℝ) (ht : t∈Ioo 0 T)
    (hp : ∀ s∈Icc 0 T, ∀ x, 0<q (s,x)) (n : ℕ) :
    HasDerivAt (scalarEvenScoreMoment q L n)
      (∫ x in Icc 0 L, scalarEvenScoreTimeIntegrand q n (t,x)) t := by
  let K : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 L
  have hpn (z : ℝ × ℝ) (hz : z∈K) : q z≠0 := (hp z.1 hz.1 z.2).ne'
  have hs : ContinuousOn (scalarTimeScore q) K :=
    (smooth_partialY q hq).continuous.continuousOn.div hq.continuous.continuousOn hpn
  have hsd : ContinuousOn (scalarTimeScoreDerivative q) K :=
    (((smooth_partialY _ (smooth_partialX q hq)).continuous.continuousOn.mul
      hq.continuous.continuousOn).sub
      ((smooth_partialY q hq).continuous.continuousOn.mul
        (smooth_partialX q hq).continuous.continuousOn)).div
      (hq.continuous.continuousOn.pow 2) (fun z hz => pow_ne_zero _ (hpn z hz))
  apply hasDerivAt_integral_Icc_local
    (fun s x => q (s,x)*(scalarTimeScore q (s,x))^(2*n+2))
    (fun s x => scalarEvenScoreTimeIntegrand q n (s,x)) 0 L 0 T t ht.1 ht.2
  · exact hq.continuous.continuousOn.mul (hs.pow _)
  · exact ((smooth_partialX q hq).continuous.continuousOn.mul (hs.pow _)).add
      (((hq.continuous.continuousOn.mul continuousOn_const).mul (hs.pow _)).mul hsd)
  · intro s hst x _
    have hd := (smooth_slice_derivative_x q hq s x).mul
      ((scalarTimeScore_hasDerivAt q hq s x (hp s hst x).ne').pow (2*n+2))
    convert hd using 1 <;> simp only [scalarEvenScoreTimeIntegrand,Pi.mul_apply,Pi.pow_apply,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show 2*n+2-1=2*n+1 by omega] <;> ring

/-- The score variation induced by a divergence q_t=(q F)_x. The mixed
derivative and both product rules are computed, not supplied as flux data. -/
theorem scalarScore_divergence_variation (q F : ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hF : ContDiff ℝ ∞ F) (hp : ∀ x, 0<q x) (x : ℝ) :
    (deriv (deriv (fun y => q y*F y)) x*q x-
      deriv q x*deriv (fun y => q y*F y) x)/(q x)^2 =
      deriv (deriv F) x+deriv (scalarScore q) x*F x+scalarScore q x*deriv F x := by
  have dq := hq.differentiable (by simp)
  have df := hF.differentiable (by simp)
  have ddq := (contDiff_infty_iff_deriv.mp hq).2.differentiable (by simp)
  have ddf := (contDiff_infty_iff_deriv.mp hF).2.differentiable (by simp)
  have hprod : deriv (fun y => q y*F y)=(fun y => deriv q y*F y+q y*deriv F y) :=
    funext (fun y => ((dq y).hasDerivAt.mul (df y).hasDerivAt).deriv)
  have hprod2 : deriv (deriv (fun y => q y*F y)) x=
      deriv (deriv q) x*F x+deriv q x*deriv F x+
        (deriv q x*deriv F x+q x*deriv (deriv F) x) := by
    rw [hprod]
    exact (((ddq x).hasDerivAt.mul (df x).hasDerivAt).add
      ((dq x).hasDerivAt.mul (ddf x).hasDerivAt)).deriv
  have hscore : deriv (scalarScore q) x=
      (deriv (deriv q) x*q x-deriv q x*deriv q x)/(q x)^2 :=
    ((ddq x).hasDerivAt.div (dq x).hasDerivAt (hp x).ne').deriv
  rw [hprod2,hprod,hscore]
  dsimp [scalarScore]
  field_simp [(hp x).ne']
  <;> ring

theorem scalarEvenScoreTimeIntegrand_eq_spatial (q : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (t : ℝ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ x, 0<q (t,x))
    (heq : ∀ x, partialX q (t,x)=deriv (fun y => q (t,y)*F y) x)
    (n : ℕ) (x : ℝ) :
    scalarEvenScoreTimeIntegrand q n (t,x)=
      scalarScoreSpatialRate (fun y => q (t,y)) F n x := by
  have hslice : ContDiff ℝ ∞ (fun x => q (t,x)) :=
    hq.comp (contDiff_const.prodMk contDiff_id)
  have hd : partialY (partialX q) (t,x)=deriv (deriv (fun y => q (t,y)*F y)) x := by
    rw [← (smooth_slice_derivative_y _ (smooth_partialX q hq) t x).deriv]
    exact congrArg (fun f => deriv f x) (funext heq)
  have hscore : scalarTimeScoreDerivative q (t,x)=
      deriv (deriv F) x+deriv (scalarScore (fun y => q (t,y))) x*F x+
        scalarScore (fun y => q (t,y)) x*deriv F x := by
    dsimp [scalarTimeScoreDerivative]
    rw [hd,heq x,← (smooth_slice_derivative_y q hq t x).deriv]
    exact scalarScore_divergence_variation _ F hslice hF hp x
  simp only [scalarEvenScoreTimeIntegrand,scalarScoreSpatialRate,hscore,heq x,
    scalarTimeScore_slice q hq t x]

/-- Time derivative of every even score moment along a scalar divergence
equation. This removes the previous gap between a spatial rate expression
and a derivative of the actual moment, without asserting scalar existence. -/
theorem scalarEvenScoreMoment_hasDerivAt (q : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (L T t : ℝ) (ht : t∈Ioo 0 T)
    (hp : ∀ s∈Icc 0 T, ∀ x, 0<q (s,x))
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (heq : ∀ x, partialX q (t,x)=deriv (fun y => q (t,y)*F y) x)
    (n : ℕ) :
    HasDerivAt (scalarEvenScoreMoment q L n)
      (∫ x in Icc 0 L, scalarScoreSpatialRate (fun y => q (t,y)) F n x) t := by
  have h := scalarEvenScoreMoment_hasDerivAt_raw q hq L T t ht hp n
  simpa only [scalarEvenScoreTimeIntegrand_eq_spatial q hq t F hF
    (hp t ⟨ht.1.le,ht.2.le⟩) heq] using h

end
end LSV
