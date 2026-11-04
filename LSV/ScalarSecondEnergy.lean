import LSV.ScalarDifferentiatedErrorBudget

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- The initial first derivative is a convolution of r', not an estimate
using the size of K'. This retains uniformity in the smoothing radius. -/
theorem smoothed_initial_derivative_square (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1) :
    d.smoothedSquare K.derivative 0≤∫ y in Icc 0 d.L, (deriv d.r y)^2 := by
  have hr' := (contDiff_infty_iff_deriv.mp d.smooth_r).2
  have he (x : ℝ) : d.smoothedDensity K.derivative 0 x=
      K.densityConvolution (deriv d.r) x := by
    have hh := d.weakLaw_initial (K.derivative.circleTest x)
    simp_rw [K.derivative.circleTest_coe d.hL] at hh
    have hibp := periodic_ibp_Icc d.r (deriv d.r) (K.reflected x)
      (fun y => -K.derivative.value (x-y)) d.L d.hL.le d.periodic_r
      (K.reflected_periodic x)
      (fun y => (d.smooth_r.differentiable (by simp) y).hasDerivAt)
      (fun y => by
        have hd := (K.reflected_smooth x).differentiable (by simp) y |>.hasDerivAt
        rwa [K.reflected_deriv] at hd)
      hr'.continuous ((K.derivative.smooth.continuous.comp
        (continuous_const.sub continuous_id)).neg)
    simp_rw [mul_neg,integral_neg] at hibp
    exact hh.trans (neg_injective hibp)
  unfold smoothedSquare
  simp_rw [he]
  simpa only [ScalarPeriodicKernel.densityConvolution,mul_comm] using
    K.nonnegative_convolution_square d.hL hn hm (deriv d.r)
      hr'.continuous.integrableOn_Icc (hr'.continuous.pow 2).integrableOn_Icc

/-- Reusable energy implication for any smooth kernel, including signed
derivative kernels. Initial and error bounds are discharged separately. -/
theorem smoothed_gradient_square_of_budgets (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (m E C : ℝ) (hm : 0<m)
    (ha : ∀ t∈Icc 0 d.T, ∀ x, m≤d.a (t,x))
    (hi : d.smoothedSquare K 0≤E)
    (he : (∫ tx, (d.smoothedFirstOrderError K tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤C) :
    (∫ tx, (d.smoothedDensity K.derivative tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤
      2/m*(E+C/(2*m)) := by
  have hec : Continuous (fun tx : ℝ × ℝ => (d.smoothedFirstOrderError K tx.1 tx.2)^2) :=
    ((((d.smoothedFlux_joint_continuous K.derivative).sub
      (d.smooth_a.continuous.mul (d.smoothedDensity_joint_continuous K.derivative))).add
      (d.smoothedFlux_joint_continuous K))).pow 2
  have hei : Integrable (fun tx : ℝ × ℝ => (d.smoothedFirstOrderError K tx.1 tx.2)^2)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
        (fun t x => (d.smoothedFirstOrderError K t x)^2) hec
  have hgi : Integrable (fun tx : ℝ × ℝ => (d.smoothedDensity K.derivative tx.1 tx.2)^2)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
        (fun t x => (d.smoothedDensity K.derivative t x)^2)
        ((d.smoothedDensity_joint_continuous K.derivative).pow 2)
  have htime (F : ℝ × ℝ → ℝ) (hF : Integrable F d.scalarOccupationBase) :
      (∫ t in 0..d.T, ∫ x in Icc 0 d.L, F (t,x))=∫ tx, F tx ∂d.scalarOccupationBase := by
    unfold scalarOccupationBase
    rw [integral_prod _ hF]
    rw [intervalIntegral.integral_of_le d.hT.le,← integral_Icc_eq_integral_Ioc]
    rfl
  have hb := d.smoothedSquare_integrated_energy K m d.T hm ha ⟨d.hT.le,le_rfl⟩
  rw [htime _ hgi,htime _ hei] at hb
  have hn : 0≤d.smoothedSquare K d.T := integral_nonneg (fun _ => sq_nonneg _)
  have hmult := mul_le_mul_of_nonneg_left he (show 0≤1/(2*m) by positivity)
  have hmult' : (1/(2*m))*(∫ tx, (d.smoothedFirstOrderError K tx.1 tx.2)^2
      ∂d.scalarOccupationBase)≤C/(2*m) := by
    convert hmult using 1 <;> ring
  have heq : 2/m*(E+C/(2*m))=(2*(E+C/(2*m)))/m := by ring
  rw [heq]
  apply (le_div_iff₀ hm).mpr
  nlinarith only [hb,hn,hi,hmult']

/-- A second spatial derivative budget for regularizations of the same q,
uniform in the compact smoothing radius. The H1 input is obtained from the
actual construction in the following theorem, not added to the book's data. -/
theorem compact_smoothed_second_square_uniform_of_H1 (d : SmoothPeriodicScalarInput)
    (Q : ℝ × ℝ → ℝ) (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (hq2 : Integrable (fun tx => (d.weakDensity tx)^2) (activePriceMeasure d.T d.L))
    (hQ2 : Integrable (fun tx => (Q tx)^2) (activePriceMeasure d.T d.L)) :
    ∃ C : ℝ, 0≤C ∧ ∀ δ : ℝ, ∀ hδ : 0<δ, δ<d.L/2 →
      let K := scalarCompactKernel d.L δ d.hL hδ
      (∫ tx, (d.smoothedDensity K.derivative.derivative tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤C := by
  obtain ⟨m,_,_,hm,_,ha,_⟩ := d.parabolic_coefficient_budgets
  obtain ⟨C,hC,herr⟩ := d.compact_differentiated_error_square_uniform Q hQ hq2 hQ2
  let E := ∫ y in Icc 0 d.L, (deriv d.r y)^2
  refine ⟨2/m*(E+C/(2*m)),by dsimp [E]; positivity,?_⟩
  intro δ hδ hsmall
  let K := scalarCompactKernel d.L δ d.hL hδ
  exact d.smoothed_gradient_square_of_budgets K.derivative m E C hm
    (fun t ht x => (ha t ht x).1)
    (d.smoothed_initial_derivative_square K (scalarCompactKernel_nonnegative _ _ _ _)
      (scalarCompactKernel_mass _ _ _ _ hsmall)) (herr δ hδ hsmall)

theorem compact_smoothed_second_square_uniform (d : SmoothPeriodicScalarInput) :
    ∃ C : ℝ, 0≤C ∧ ∀ δ : ℝ, ∀ hδ : 0<δ, δ<d.L/2 →
      let K := scalarCompactKernel d.L δ d.hL hδ
      (∫ tx, (d.smoothedDensity K.derivative.derivative tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤C := by
  obtain ⟨Q,hQ,hq2,hQ2⟩ := d.weakDensity_H1_regular
  exact d.compact_smoothed_second_square_uniform_of_H1 Q hQ hq2 hQ2

end SmoothPeriodicScalarInput
end
end LSV
