import LSV.ScalarIteratedSmoothing

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- At arbitrary derivative order the leading commutator only sees the
highest KNOWN density derivative. The remainder uses its already constructed
lower-order product derivative. No next density derivative is assumed. -/
theorem jet_error_convolution (d : SmoothPeriodicScalarInput) (n : ℕ)
    (j : ScalarWeakJet d.T d.L d.weakDensity n) (G : ℝ × ℝ → ℝ)
    (hG : HasScalarPeriodicWeakDerivative d.T d.L (scalarLowerProductJet d.a j.value n) G)
    (K : ScalarPeriodicKernel d.L) :
    ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      d.smoothedFirstOrderError (K.iterDerivative n) t x=
        K.firstOrderConvolution
          ⟨fun y => d.a (t,y),d.smooth_a.comp (contDiff_const.prodMk contDiff_id),d.periodic_a t⟩
          (fun y => j.value n (t,y)) x+
        K.densityConvolution (fun y => G (t,y)+scalarLowerProductJet d.a j.value n (t,y)) x := by
  let B := scalarLowerProductJet d.a j.value n
  have hcv := scalar_weak_convolution d.T d.L d.hL B G hG K
  rw [← compactTimeMeasure_eq_active] at hcv
  have ha : Integrable (fun tx => d.a tx*j.value n tx) d.scalarOccupationBase := by
    rw [d.scalarOccupationBase_eq_active]
    simpa only [mul_comm] using scalar_periodic_product_integrable d.T d.L (j.value n) d.a
      (j.integrable n le_rfl) d.smooth_a.continuous
  have hB : Integrable B d.scalarOccupationBase := by rw [d.scalarOccupationBase_eq_active]; exact hG.1
  have hGi : Integrable G d.scalarOccupationBase := by rw [d.scalarOccupationBase_eq_active]; exact hG.2.1
  have hA := d.smoothedFlux_jet_convolution n j K.derivative
  have hq := d.smoothedDensity_jet_convolution n j K.derivative
  simp only [ScalarPeriodicKernel.iterDerivative_commute] at hA hq
  filter_upwards [hcv,hA,hq,d.smoothedFlux_jet_convolution n j K,
    ha.prod_right_ae,hB.prod_right_ae,hGi.prod_right_ae] with t ht hAt hqt hBt hai hbi hgi
  filter_upwards [hAt,hqt,hBt] with x hAx hqx hBx
  have hsplit (J : ScalarPeriodicKernel d.L) :
      J.densityConvolution (fun y => scalarProductJet d.a j.value n (t,y)) x=
      J.densityConvolution (fun y => d.a (t,y)*j.value n (t,y)) x+
        J.densityConvolution (fun y => B (t,y)) x := by
    rw [scalarProductJet_decomposition]
    exact J.densityConvolution_add d.hL _ _ hai hbi x
  unfold smoothedFirstOrderError ScalarPeriodicKernel.firstOrderConvolution
  rw [hAx,hqx,hBx,hsplit K.derivative,hsplit K,
    K.densityConvolution_add d.hL _ _ hgi hbi x,ht x]
  ring

theorem compact_jet_error_square_uniform (d : SmoothPeriodicScalarInput) (n : ℕ)
    (j : ScalarWeakJet d.T d.L d.weakDensity n) :
    ∃ C : ℝ, 0≤C ∧ ∀ δ : ℝ, ∀ hδ : 0<δ, δ<d.L/2 →
      let K := scalarCompactKernel d.L δ d.hL hδ
      (∫ tx, (d.smoothedFirstOrderError (K.iterDerivative n) tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤C := by
  obtain ⟨_,A,B,_,hA,ha,hLip⟩ := d.parabolic_coefficient_budgets
  obtain ⟨G,hG,hB2,hG2⟩ := scalarLowerProductJet_regular d.T d.L d.a d.smooth_a d.periodic_a
    j.value n j.integrable j.square j.derivative
  let S := fun tx => G tx+scalarLowerProductJet d.a j.value n tx
  have hS : Integrable S d.scalarOccupationBase := by
    rw [d.scalarOccupationBase_eq_active]
    exact hG.2.1.add hG.1
  have hS2 : Integrable (fun tx => (S tx)^2) d.scalarOccupationBase := by
    rw [d.scalarOccupationBase_eq_active]
    exact integrable_square_add hG.2.1.aestronglyMeasurable hG.1.aestronglyMeasurable hG2 hB2
  have hQi : Integrable (j.value n) d.scalarOccupationBase := by
    rw [d.scalarOccupationBase_eq_active]; exact j.integrable n le_rfl
  have hQ2 : Integrable (fun tx => (j.value n tx)^2) d.scalarOccupationBase := by
    rw [d.scalarOccupationBase_eq_active]; exact j.square n le_rfl
  let D := ((B:ℝ)*scalarBumpDerivativeMoment+A)^2
  let C := 2*D*(∫ tx, (j.value n tx)^2 ∂d.scalarOccupationBase)+2*(∫ tx, (S tx)^2 ∂d.scalarOccupationBase)
  refine ⟨C,by dsimp [C,D]; positivity,?_⟩
  intro δ hδ hs
  let K := scalarCompactKernel d.L δ d.hL hδ
  let J := K.iterDerivative n
  have hc : Continuous (fun tx : ℝ × ℝ => d.smoothedFirstOrderError J tx.1 tx.2) :=
    ((d.smoothedFlux_joint_continuous J.derivative).sub
      (d.smooth_a.continuous.mul (d.smoothedDensity_joint_continuous J.derivative))).add
      (d.smoothedFlux_joint_continuous J)
  have hei : Integrable (fun tx => (d.smoothedFirstOrderError J tx.1 tx.2)^2) d.scalarOccupationBase :=
    continuous_rect_integrable d.T d.L (fun t x => (d.smoothedFirstOrderError J t x)^2) (hc.pow 2)
  have hb : (fun t => ∫ x in Icc 0 d.L, (d.smoothedFirstOrderError J t x)^2)
      ≤ᵐ[compactTimeMeasure d.T] (fun t => 2*D*(∫ y in Icc 0 d.L, (j.value n (t,y))^2)+
        2*(∫ y in Icc 0 d.L, (S (t,y))^2)) := by
    filter_upwards [d.jet_error_convolution n j G hG K,hQi.prod_right_ae,hQ2.prod_right_ae,
      hS.prod_right_ae,hS2.prod_right_ae,ae_restrict_mem measurableSet_Icc]
      with t ht hti hts hsi hss htime
    let P : ScalarPeriodicKernel d.L := ⟨fun y => d.a (t,y),
      d.smooth_a.comp (contDiff_const.prodMk contDiff_id),d.periodic_a t⟩
    have he : (∫ x in Icc 0 d.L, (d.smoothedFirstOrderError J t x)^2)=
        ∫ x in Icc 0 d.L, (K.firstOrderConvolution P (fun y => j.value n (t,y)) x+
          K.densityConvolution (fun y => S (t,y)) x)^2 :=
      integral_congr_ae (ht.mono (fun x hx => congrArg (fun u : ℝ => u^2) hx))
    rw [he]
    exact K.firstOrder_plus_source_square P d.hL (scalarCompactKernel_nonnegative _ _ _ _)
      (scalarCompactKernel_mass _ _ _ _ hs) A hA (fun y => (ha t htime y).2) B (hLip t htime)
      scalarBumpDerivativeMoment scalarBumpDerivativeMoment_nonnegative
      (scalarCompactKernel_derivative_budget _ _ _ _ hs) _ _ hti hsi hts hss
  have hi := integral_mono_ae hei.integral_prod_left
    ((hQ2.integral_prod_left.const_mul (2*D)).add (hS2.integral_prod_left.const_mul 2)) hb
  simp only [Pi.add_apply] at hi
  rw [integral_add (hQ2.integral_prod_left.const_mul (2*D)) (hS2.integral_prod_left.const_mul 2),
    integral_const_mul,integral_const_mul,← integral_prod _ hQ2,← integral_prod _ hS2,
    ← integral_prod _ hei] at hi
  exact hi

/-- The next derivative of the regularization is uniformly square integrable
from the known finite weak jet. The constant is independent of the smoothing
radius, but may depend on the derivative order and the fixed torus. -/
theorem compact_jet_next_energy (d : SmoothPeriodicScalarInput) (n : ℕ)
    (j : ScalarWeakJet d.T d.L d.weakDensity n) :
    ∃ C : ℝ, 0≤C ∧ ∀ δ : ℝ, ∀ hδ : 0<δ, δ<d.L/2 →
      let K := scalarCompactKernel d.L δ d.hL hδ
      (∫ tx, (d.smoothedDensity (K.iterDerivative (n+1)) tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤C := by
  obtain ⟨m,_,_,hm,_,ha,_⟩ := d.parabolic_coefficient_budgets
  obtain ⟨C,hC,herr⟩ := d.compact_jet_error_square_uniform n j
  let P : ScalarPeriodicKernel d.L := ⟨d.r,d.smooth_r,d.periodic_r⟩
  let E := ∫ y in Icc 0 d.L, ((P.iterDerivative n).value y)^2
  refine ⟨2/m*(E+C/(2*m)),by dsimp [E]; positivity,?_⟩
  intro δ hδ hs
  let K := scalarCompactKernel d.L δ d.hL hδ
  exact d.smoothed_gradient_square_of_budgets (K.iterDerivative n) m E C hm
    (fun t ht x => (ha t ht x).1)
    (d.smoothed_initial_iterated_square K n (scalarCompactKernel_nonnegative _ _ _ _)
      (scalarCompactKernel_mass _ _ _ _ hs)) (herr δ hδ hs)

end SmoothPeriodicScalarInput
end
end LSV
