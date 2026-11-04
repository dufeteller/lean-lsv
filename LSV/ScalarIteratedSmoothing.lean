import LSV.ScalarWeakJets

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ScalarPeriodicKernel
variable {L : ℝ}

def iterDerivative (K : ScalarPeriodicKernel L) : ℕ → ScalarPeriodicKernel L
  | 0 => K
  | n+1 => (K.iterDerivative n).derivative

theorem iterDerivative_commute (K : ScalarPeriodicKernel L) (n : ℕ) :
    K.derivative.iterDerivative n=(K.iterDerivative n).derivative := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterDerivative,ih]

theorem convolution_smooth_derivative (K P : ScalarPeriodicKernel L) (hL : 0<L) (x : ℝ) :
    K.derivative.densityConvolution P.value x=K.densityConvolution P.derivative.value x := by
  have hi := periodic_ibp_Icc P.value P.derivative.value (K.reflected x)
    (fun y => -K.derivative.value (x-y)) L hL.le P.periodic (K.reflected_periodic x)
    (fun y => (P.smooth.differentiable (by simp) y).hasDerivAt)
    (fun y => by
      have h := (K.reflected_smooth x).differentiable (by simp) y |>.hasDerivAt
      rwa [K.reflected_deriv] at h)
    P.derivative.smooth.continuous ((K.derivative.smooth.continuous.comp
      (continuous_const.sub continuous_id)).neg)
  simp_rw [mul_neg,integral_neg] at hi
  exact neg_injective hi

theorem iterated_convolution_smooth (K P : ScalarPeriodicKernel L) (hL : 0<L) (n : ℕ) (x : ℝ) :
    (K.iterDerivative n).densityConvolution P.value x=
      K.densityConvolution (P.iterDerivative n).value x := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    change (K.iterDerivative n).derivative.densityConvolution P.value x=_
    rw [(K.iterDerivative n).convolution_smooth_derivative P hL x,ih P.derivative,iterDerivative_commute]
    rfl

end ScalarPeriodicKernel

theorem scalar_weak_iterated_convolution (T L : ℝ) (hL : 0<L)
    (f : ℕ → ℝ × ℝ → ℝ) (n : ℕ)
    (hd : ∀ k<n, HasScalarPeriodicWeakDerivative T L (f k) (f (k+1)))
    (K : ScalarPeriodicKernel L) :
    ∀ᵐ t ∂activeTimeMeasure T, ∀ x,
      K.densityConvolution (fun y => f n (t,y)) x=
        (K.iterDerivative n).densityConvolution (fun y => f 0 (t,y)) x := by
  induction n generalizing K with
  | zero => exact ae_of_all _ (fun _ _ => rfl)
  | succ n ih =>
    have h₁ := scalar_weak_convolution T L hL (f n) (f (n+1)) (hd n (by omega)) K
    have h₂ := ih (fun k hk => hd k (by omega)) K.derivative
    filter_upwards [h₁,h₂] with t ht₁ ht₂
    intro x
    rw [ht₁ x,ht₂ x,ScalarPeriodicKernel.iterDerivative_commute]
    rfl

namespace SmoothPeriodicScalarInput

theorem smoothedDensity_jet_convolution (d : SmoothPeriodicScalarInput) (n : ℕ)
    (j : ScalarWeakJet d.T d.L d.weakDensity n) (K : ScalarPeriodicKernel d.L) :
    ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      d.smoothedDensity (K.iterDerivative n) t x=K.densityConvolution (fun y => j.value n (t,y)) x := by
  have h := scalar_weak_iterated_convolution d.T d.L d.hL j.value n j.derivative K
  rw [← compactTimeMeasure_eq_active] at h
  filter_upwards [h,d.smoothedDensity_occupation_sections (K.iterDerivative n)] with t ht ho
  filter_upwards [ho] with x hx
  rw [ht x,j.zero]
  exact hx

theorem smoothedFlux_jet_convolution (d : SmoothPeriodicScalarInput) (n : ℕ)
    (j : ScalarWeakJet d.T d.L d.weakDensity n) (K : ScalarPeriodicKernel d.L) :
    ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      d.smoothedFlux (K.iterDerivative n) t x=
        K.densityConvolution (fun y => scalarProductJet d.a j.value n (t,y)) x := by
  have h := scalar_weak_iterated_convolution d.T d.L d.hL (scalarProductJet d.a j.value) n
    (fun k hk => scalarProductJet_weak_derivative d.T d.L d.a d.smooth_a d.periodic_a j.value k
      (fun i hi => j.derivative i (by omega))) K
  rw [← compactTimeMeasure_eq_active] at h
  filter_upwards [h,d.smoothedFlux_occupation_sections (K.iterDerivative n)] with t ht ho
  filter_upwards [ho] with x hx
  rw [ht x]
  simpa only [scalarProductJet,j.zero,ScalarPeriodicKernel.densityConvolution] using hx

theorem smoothed_initial_iterated_square (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (n : ℕ) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1) :
    let P : ScalarPeriodicKernel d.L := ⟨d.r,d.smooth_r,d.periodic_r⟩
    d.smoothedSquare (K.iterDerivative n) 0≤∫ y in Icc 0 d.L, ((P.iterDerivative n).value y)^2 := by
  let P : ScalarPeriodicKernel d.L := ⟨d.r,d.smooth_r,d.periodic_r⟩
  have he (x : ℝ) : d.smoothedDensity (K.iterDerivative n) 0 x=
      K.densityConvolution (P.iterDerivative n).value x := by
    have h := d.weakLaw_initial ((K.iterDerivative n).circleTest x)
    simp_rw [(K.iterDerivative n).circleTest_coe d.hL] at h
    exact h.trans (K.iterated_convolution_smooth P d.hL n x)
  unfold smoothedSquare
  simp_rw [he]
  simpa only [ScalarPeriodicKernel.densityConvolution,mul_comm] using
    K.nonnegative_convolution_square d.hL hn hm (P.iterDerivative n).value
      (P.iterDerivative n).smooth.continuous.integrableOn_Icc
      ((P.iterDerivative n).smooth.continuous.pow 2).integrableOn_Icc

theorem compact_jet_test_tendsto (d : SmoothPeriodicScalarInput) (n : ℕ)
    (f : ℕ → ℝ × ℝ → ℝ) (h0 : f 0=d.weakDensity)
    (hd : ∀ k<n, HasScalarPeriodicWeakDerivative d.T d.L (f k) (f (k+1)))
    (φ : scalarPeriodicTests d.L) :
    Tendsto (fun m => ∫ tx,
      d.smoothedDensity ((scalarCompactKernel d.L (scalarSmoothingRadius d.L m)
        d.hL (scalarSmoothingRadius_pos d.hL m)).iterDerivative n) tx.1 tx.2*φ tx ∂d.scalarOccupationBase)
      atTop (𝓝 (∫ tx, f n tx*φ tx ∂d.scalarOccupationBase)) := by
  induction n generalizing φ with
  | zero =>
    simpa only [ScalarPeriodicKernel.iterDerivative,h0] using
      d.compact_test_integral_tendsto φ φ.property.1 φ.property.2
  | succ n ih =>
    have he := ih (fun k hk => hd k (by omega)) (scalarDerivativeTest d.L φ)
    have hlim := (hd n (by omega)).2.2 φ
    rw [← d.scalarOccupationBase_eq_active] at hlim
    have hseq (m : ℕ) :
        (∫ tx, d.smoothedDensity ((scalarCompactKernel d.L (scalarSmoothingRadius d.L m)
          d.hL (scalarSmoothingRadius_pos d.hL m)).iterDerivative (n+1)) tx.1 tx.2*φ tx ∂d.scalarOccupationBase)=
        -(∫ tx, d.smoothedDensity ((scalarCompactKernel d.L (scalarSmoothingRadius d.L m)
          d.hL (scalarSmoothingRadius_pos d.hL m)).iterDerivative n) tx.1 tx.2*
          scalarPeriodicDerivative d.L φ tx ∂d.scalarOccupationBase) := by
      have h := d.smoothed_periodic_ibp
        ((scalarCompactKernel d.L (scalarSmoothingRadius d.L m) d.hL
          (scalarSmoothingRadius_pos d.hL m)).iterDerivative n) φ
      change _= -_ at h
      simp only [ScalarPeriodicKernel.iterDerivative]
      linarith
    simp_rw [hseq,hlim]
    exact he.neg

end SmoothPeriodicScalarInput
end
end LSV
