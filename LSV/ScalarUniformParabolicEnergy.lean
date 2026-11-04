import LSV.ScalarSmoothedFirstOrderBudget
import LSV.ScalarPrimitiveParabolicBudgets

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

theorem nonnegative_smoothed_initial_square (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1) :
    d.smoothedSquare K 0≤∫ y in Icc 0 d.L, (d.r y)^2 := by
  have heq (x : ℝ) : d.smoothedDensity K 0 x=
      ∫ y in Icc 0 d.L, K.value (x-y)*d.r y := by
    have hh := d.weakLaw_initial (K.circleTest x)
    simp_rw [K.circleTest_coe d.hL] at hh
    change d.smoothedDensity K 0 x=_ at hh
    rw [hh]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => mul_comm _ _)
  unfold smoothedSquare
  simp_rw [heq]
  exact K.nonnegative_convolution_square d.hL hn hm d.r
    d.smooth_r.continuous.integrableOn_Icc (d.smooth_r.continuous.pow 2).integrableOn_Icc

/-- Closed parabolic energy estimate for the regularizations of the SAME
constructed scalar law. Every constant follows from primitive data. None
depends on the regularizing radius; no regularity of q is supplied. This is
an H1 budget, not yet a smoothness or strict-positivity theorem for q. -/
theorem compact_smoothed_energy_uniform (d : SmoothPeriodicScalarInput) :
    ∃ m C : ℝ, 0<m ∧ 0≤C ∧ ∀ δ : ℝ, ∀ hδ : 0<δ, δ<d.L/2 →
      ∀ t∈Icc 0 d.T,
      let K := scalarCompactKernel d.L δ d.hL hδ
      d.smoothedSquare K t+(m/2)*
        (∫ s in 0..t, ∫ x in Icc 0 d.L, (d.smoothedDensity K.derivative s x)^2)≤C := by
  obtain ⟨m,A,B,hm,hA,hab,hLip⟩ := d.parabolic_coefficient_budgets
  obtain ⟨C,hC,herr⟩ := d.compact_firstOrderError_square_budget A hA
    (fun t ht y => (hab t ht y).2) B hLip
  let E0 := ∫ y in Icc 0 d.L, (d.r y)^2
  refine ⟨m,E0+C/(2*m),hm,add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (div_nonneg hC (by positivity)),?_⟩
  intro δ hδ hsmall t ht
  let K := scalarCompactKernel d.L δ d.hL hδ
  have hb := d.smoothedSquare_integrated_energy K m t hm
    (fun s hs x => (hab s hs x).1) ht
  have hinit := d.nonnegative_smoothed_initial_square K
    (scalarCompactKernel_nonnegative _ _ _ _) (scalarCompactKernel_mass _ _ _ _ hsmall)
  let E := fun s => ∫ x in Icc 0 d.L, (d.smoothedFirstOrderError K s x)^2
  have hc : Continuous (fun tx : ℝ × ℝ => (d.smoothedFirstOrderError K tx.1 tx.2)^2) :=
    ((((d.smoothedFlux_joint_continuous K.derivative).sub
      (d.smooth_a.continuous.mul (d.smoothedDensity_joint_continuous K.derivative))).add
      (d.smoothedFlux_joint_continuous K))).pow 2
  have hi : Integrable (fun tx : ℝ × ℝ => (d.smoothedFirstOrderError K tx.1 tx.2)^2)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
        (fun s x => (d.smoothedFirstOrderError K s x)^2) hc
  have hE : (∫ s in 0..t, E s)≤C := by
    rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
    have hle : volume.restrict (Icc 0 t)≤compactTimeMeasure d.T :=
      Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl
    have hmon := integral_mono_measure hle
      (ae_of_all _ (fun s => integral_nonneg (fun x => sq_nonneg (d.smoothedFirstOrderError K s x))))
      hi.integral_prod_left
    have hfull : (∫ s, E s ∂compactTimeMeasure d.T)≤C := by
      have hh := herr δ hδ hsmall
      unfold scalarOccupationBase at hh
      rwa [integral_prod _ hi] at hh
    exact hmon.trans hfull
  have hm' : 0≤1/(2*m) := by positivity
  exact hb.trans ((add_le_add hinit (mul_le_mul_of_nonneg_left hE hm')).trans_eq (by
    dsimp only [E0]
    ring))

/-- In particular the spatial derivative has a square budget on the entire
closed time interval, uniformly in the compact smoothing radius. -/
theorem compact_smoothed_gradient_square_uniform (d : SmoothPeriodicScalarInput) :
    ∃ C : ℝ, 0≤C ∧ ∀ δ : ℝ, ∀ hδ : 0<δ, δ<d.L/2 →
      let K := scalarCompactKernel d.L δ d.hL hδ
      (∫ tx, (d.smoothedDensity K.derivative tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤C := by
  obtain ⟨m,C,hm,hC,hb⟩ := d.compact_smoothed_energy_uniform
  refine ⟨2*C/m,by positivity,?_⟩
  intro δ hδ hsmall
  let K := scalarCompactKernel d.L δ d.hL hδ
  have he := hb δ hδ hsmall d.T ⟨d.hT.le,le_rfl⟩
  have hn : 0≤d.smoothedSquare K d.T := integral_nonneg (fun _ => sq_nonneg _)
  have hi : Integrable (fun tx : ℝ × ℝ => (d.smoothedDensity K.derivative tx.1 tx.2)^2)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
        (fun t x => (d.smoothedDensity K.derivative t x)^2)
        ((d.smoothedDensity_joint_continuous K.derivative).pow 2)
  change (∫ tx, (d.smoothedDensity K.derivative tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤2*C/m
  unfold scalarOccupationBase
  rw [integral_prod _ hi]
  change (∫ t in Icc 0 d.T, ∫ x in Icc 0 d.L, (d.smoothedDensity K.derivative t x)^2)≤_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le d.hT.le]
  apply (le_div_iff₀ hm).mpr
  dsimp only at he
  nlinarith

end SmoothPeriodicScalarInput
end
end LSV
