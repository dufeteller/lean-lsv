import LSV.ScalarRectangleEmbedding

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- Space-time contraction for an actual continuous version of a convolution.
The source may be signed and only square integrable. -/
theorem convolution_square_budget (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1)
    (f F : ℝ × ℝ → ℝ) (hi : Integrable f d.scalarOccupationBase)
    (hs : Integrable (fun tx => (f tx)^2) d.scalarOccupationBase) (hF : Continuous F)
    (he : ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      F (t,x)=K.densityConvolution (fun y => f (t,y)) x) :
    (∫ tx, (F tx)^2 ∂d.scalarOccupationBase)≤
      ∫ tx, (f tx)^2 ∂d.scalarOccupationBase := by
  have hFi : Integrable (fun tx => (F tx)^2) d.scalarOccupationBase :=
    continuous_rect_integrable d.T d.L (fun t x => (F (t,x))^2) (hF.pow 2)
  have hp : (fun t => ∫ x in Icc 0 d.L, (F (t,x))^2)≤ᵐ[compactTimeMeasure d.T]
      (fun t => ∫ x in Icc 0 d.L, (f (t,x))^2) := by
    filter_upwards [he,hi.prod_right_ae,hs.prod_right_ae] with t ht hti hts
    rw [integral_congr_ae (ht.mono (fun x hx => congrArg (fun u : ℝ => u^2) hx))]
    simpa only [ScalarPeriodicKernel.densityConvolution,mul_comm] using
      K.nonnegative_convolution_square d.hL hn hm _ hti hts
  have h := integral_mono_ae hFi.integral_prod_left hs.integral_prod_left hp
  rwa [← integral_prod _ hFi,← integral_prod _ hs] at h

def densityJetBudget (d : SmoothPeriodicScalarInput) (n : ℕ) : ℝ :=
  ∫ tx, ((d.spatialJet n).value n tx)^2 ∂d.scalarOccupationBase

def fluxJetBudget (d : SmoothPeriodicScalarInput) (n : ℕ) : ℝ :=
  ∫ tx, (scalarProductJet d.a (d.spatialJet n).value n tx)^2 ∂d.scalarOccupationBase

theorem densityJetBudget_nonnegative (d : SmoothPeriodicScalarInput) (n : ℕ) :
    0≤d.densityJetBudget n := integral_nonneg (fun _ => sq_nonneg _)

theorem fluxJetBudget_nonnegative (d : SmoothPeriodicScalarInput) (n : ℕ) :
    0≤d.fluxJetBudget n := integral_nonneg (fun _ => sq_nonneg _)

/-- No norm of a derivative of the smoothing kernel occurs in this budget. -/
theorem smoothedDensity_jet_square_budget (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1) (n : ℕ) :
    (∫ tx, (d.smoothedDensity (K.iterDerivative n) tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤
      d.densityJetBudget n := by
  apply d.convolution_square_budget K hn hm ((d.spatialJet n).value n)
    (fun tx => d.smoothedDensity (K.iterDerivative n) tx.1 tx.2)
  · rw [d.scalarOccupationBase_eq_active]; exact (d.spatialJet n).integrable n le_rfl
  · rw [d.scalarOccupationBase_eq_active]; exact (d.spatialJet n).square n le_rfl
  · exact d.smoothedDensity_joint_continuous _
  · exact d.smoothedDensity_jet_convolution n (d.spatialJet n) K

theorem smoothedFlux_jet_square_budget (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1) (n : ℕ) :
    (∫ tx, (d.smoothedFlux (K.iterDerivative n) tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤
      d.fluxJetBudget n := by
  apply d.convolution_square_budget K hn hm (scalarProductJet d.a (d.spatialJet n).value n)
    (fun tx => d.smoothedFlux (K.iterDerivative n) tx.1 tx.2)
  · rw [d.scalarOccupationBase_eq_active]
    exact scalarProductJet_integrable d.T d.L d.a d.smooth_a _ n (d.spatialJet n).integrable
  · rw [d.scalarOccupationBase_eq_active]
    exact scalarProductJet_square d.T d.L d.a d.smooth_a _ n
      (d.spatialJet n).integrable (d.spatialJet n).square
  · exact d.smoothedFlux_joint_continuous _
  · exact d.smoothedFlux_jet_convolution n (d.spatialJet n) K

/-- The genuine time derivative of the spatially smoothed nth spatial derivative. -/
def smoothedTimeJet (d : SmoothPeriodicScalarInput) (K : ScalarPeriodicKernel d.L)
    (n : ℕ) (tx : ℝ × ℝ) : ℝ :=
  (d.smoothedFlux (K.iterDerivative (n+2)) tx.1 tx.2+
    d.smoothedFlux (K.iterDerivative (n+1)) tx.1 tx.2)/2

theorem smoothedTimeJet_continuous (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (n : ℕ) : Continuous (d.smoothedTimeJet K n) :=
  ((d.smoothedFlux_joint_continuous _).add (d.smoothedFlux_joint_continuous _)).div_const 2

theorem smoothedDensity_jet_hasDerivAt_time (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (n : ℕ) (t : ℝ) (ht : t∈Ioo 0 d.T) (x : ℝ) :
    HasDerivAt (fun s => d.smoothedDensity (K.iterDerivative n) s x)
      (d.smoothedTimeJet K n (t,x)) t := by
  have h := d.smoothedDensity_hasDerivAt_time (K.iterDerivative n) t ht x
  rw [d.smoothedFlux_deriv,d.smoothedFlux_deriv] at h
  exact h

theorem smoothedTimeJet_hasDerivAt_space (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => d.smoothedTimeJet K n (t,y))
      (d.smoothedTimeJet K (n+1) (t,x)) x := by
  have h₁ := (K.iterDerivative (n+2)).weightedAverage_hasDerivAt d.hL
    (d.weakLaw t) (d.circleCoefficient t) x
  have h₂ := (K.iterDerivative (n+1)).weightedAverage_hasDerivAt d.hL
    (d.weakLaw t) (d.circleCoefficient t) x
  convert (h₁.add h₂).div_const 2 using 1 <;>
    simp only [smoothedTimeJet,smoothedFlux,ScalarPeriodicKernel.iterDerivative,Nat.add_assoc,Pi.add_apply]

theorem smoothedTimeJet_square_budget (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1) (n : ℕ) :
    (∫ tx, (d.smoothedTimeJet K n tx)^2 ∂d.scalarOccupationBase)≤
      d.fluxJetBudget (n+2)+d.fluxJetBudget (n+1) := by
  have h₁ := d.smoothedFlux_joint_continuous (K.iterDerivative (n+2))
  have h₂ := d.smoothedFlux_joint_continuous (K.iterDerivative (n+1))
  have hi₁ : Integrable (fun tx : ℝ × ℝ => (d.smoothedFlux (K.iterDerivative (n+2)) tx.1 tx.2)^2)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
    (fun t x => (d.smoothedFlux (K.iterDerivative (n+2)) t x)^2) (h₁.pow 2)
  have hi₂ : Integrable (fun tx : ℝ × ℝ => (d.smoothedFlux (K.iterDerivative (n+1)) tx.1 tx.2)^2)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
    (fun t x => (d.smoothedFlux (K.iterDerivative (n+1)) t x)^2) (h₂.pow 2)
  have hiT : Integrable (fun tx : ℝ × ℝ => (d.smoothedTimeJet K n tx)^2)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
        (fun t x => (d.smoothedTimeJet K n (t,x))^2) ((d.smoothedTimeJet_continuous K n).pow 2)
  have h := integral_mono (μ := d.scalarOccupationBase) hiT (hi₁.add hi₂)
    (fun tx => by
      dsimp only [smoothedTimeJet,Pi.add_apply]
      nlinarith [sq_nonneg (d.smoothedFlux (K.iterDerivative (n+2)) tx.1 tx.2-
        d.smoothedFlux (K.iterDerivative (n+1)) tx.1 tx.2)])
  simp only [Pi.add_apply] at h
  rw [integral_add hi₁ hi₂] at h
  exact h.trans (add_le_add (d.smoothedFlux_jet_square_budget K hn hm (n+2))
    (d.smoothedFlux_jet_square_budget K hn hm (n+1)))

end SmoothPeriodicScalarInput
end
end LSV
