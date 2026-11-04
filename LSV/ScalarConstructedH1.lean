import LSV.ScalarCompactOccupationRecovery
import LSV.ScalarUniformParabolicEnergy

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- Periodic integration by parts for a regularized constructed density and
every smooth periodic time-space test. -/
theorem smoothed_periodic_ibp (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (φ : scalarPeriodicTests d.L) :
    (∫ tx, d.smoothedDensity K tx.1 tx.2*scalarPeriodicDerivative d.L φ tx
      ∂d.scalarOccupationBase)=
      -(∫ tx, d.smoothedDensity K.derivative tx.1 tx.2*φ tx ∂d.scalarOccupationBase) := by
  have hi : Integrable (fun tx => d.smoothedDensity K tx.1 tx.2*scalarPeriodicDerivative d.L φ tx)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
    (fun t x => d.smoothedDensity K t x*scalarPeriodicDerivative d.L φ (t,x))
    ((d.smoothedDensity_joint_continuous K).mul (scalarPeriodicDerivative_continuous _ φ))
  have hi' : Integrable (fun tx => d.smoothedDensity K.derivative tx.1 tx.2*φ tx)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
    (fun t x => d.smoothedDensity K.derivative t x*φ (t,x))
    ((d.smoothedDensity_joint_continuous K.derivative).mul φ.property.1.continuous)
  unfold scalarOccupationBase
  rw [integral_prod _ hi,integral_prod _ hi',← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ (fun t => ?_)
  have hdq (x : ℝ) : HasDerivAt (d.smoothedDensity K t) (d.smoothedDensity K.derivative t x) x :=
    K.average_hasDerivAt d.hL (d.weakLaw t) x
  have hdφ (x : ℝ) : HasDerivAt (fun x => φ (t,x)) (scalarPeriodicDerivative d.L φ (t,x)) x := by
    change HasDerivAt (fun x => φ (t,x)) (partialY (φ : ℝ × ℝ → ℝ) (t,x)) x
    exact smooth_slice_derivative_y _ φ.property.1 t x
  have hpq : Function.Periodic (d.smoothedDensity K t) d.L := K.average_periodic (d.weakLaw t)
  have hcq : Continuous (d.smoothedDensity K.derivative t) :=
    (d.smoothedDensity_smooth_space K.derivative t).continuous
  have hcφ : Continuous (fun x => scalarPeriodicDerivative d.L φ (t,x)) :=
    (scalarPeriodicDerivative_continuous _ φ).comp
      ((continuous_const : Continuous (fun _ : ℝ => t)).prodMk continuous_id)
  have hh := periodic_ibp_Icc (d.smoothedDensity K t) (d.smoothedDensity K.derivative t)
    (fun x => φ (t,x)) (fun x => scalarPeriodicDerivative d.L φ (t,x)) d.L d.hL.le
    hpq (φ.property.2 t) hdq hdφ hcq hcφ
  exact hh

theorem smoothed_gradient_dual_le (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (φ : scalarPeriodicTests d.L) :
    -2*(∫ tx, d.smoothedDensity K tx.1 tx.2*scalarPeriodicDerivative d.L φ tx
      ∂d.scalarOccupationBase)-(∫ tx, (φ tx)^2 ∂d.scalarOccupationBase)≤
      ∫ tx, (d.smoothedDensity K.derivative tx.1 tx.2)^2 ∂d.scalarOccupationBase := by
  have hC := d.smoothedDensity_joint_continuous K.derivative
  have hi : Integrable (fun tx => d.smoothedDensity K.derivative tx.1 tx.2*φ tx)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
    (fun t x => d.smoothedDensity K.derivative t x*φ (t,x)) (hC.mul φ.property.1.continuous)
  have hj : Integrable (fun tx => (φ tx)^2) d.scalarOccupationBase :=
    continuous_rect_integrable d.T d.L (fun t x => (φ (t,x))^2)
    (φ.property.1.continuous.pow 2)
  have hk : Integrable (fun tx => (d.smoothedDensity K.derivative tx.1 tx.2)^2)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
    (fun t x => (d.smoothedDensity K.derivative t x)^2) (hC.pow 2)
  have hb := integral_mono_ae (μ := d.scalarOccupationBase) ((hi.const_mul 2).sub hj) hk
    (ae_of_all _ (fun tx => by
      change 2*(d.smoothedDensity K.derivative tx.1 tx.2*φ tx)-(φ tx)^2≤
        (d.smoothedDensity K.derivative tx.1 tx.2)^2
      nlinarith [sq_nonneg (d.smoothedDensity K.derivative tx.1 tx.2-φ tx)]))
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (hi.const_mul 2) hj,integral_const_mul] at hb
  rw [d.smoothed_periodic_ibp K φ]
  nlinarith

/-- Removal of the compact spatial smoothing in the derivative dual. The
budget follows from primitive input data and holds for all tests at once. -/
theorem weakDensity_unweighted_dual_budget (d : SmoothPeriodicScalarInput) :
    ∃ C : ℝ, 0≤C ∧ ∀ φ : scalarPeriodicTests d.L,
      -2*(∫ tx, d.weakDensity tx*scalarPeriodicDerivative d.L φ tx ∂activePriceMeasure d.T d.L)-
        (∫ tx, (φ tx)^2 ∂activePriceMeasure d.T d.L)≤C := by
  obtain ⟨C,hC,hb⟩ := d.compact_smoothed_gradient_square_uniform
  refine ⟨C,hC,?_⟩
  intro φ
  have he := d.compact_test_integral_tendsto (scalarPeriodicDerivative d.L φ)
    (smooth_partialY _ φ.property.1)
    (partialY_spatial_periodic _ φ.property.1 d.L φ.property.2)
  have he' := (he.const_mul (-2)).sub_const (∫ tx, (φ tx)^2 ∂d.scalarOccupationBase)
  have hle := le_of_tendsto he' (Eventually.of_forall (fun n =>
    (d.smoothed_gradient_dual_le
      (scalarCompactKernel d.L (scalarSmoothingRadius d.L n) d.hL
        (scalarSmoothingRadius_pos d.hL n)) φ).trans
      (hb _ (scalarSmoothingRadius_pos d.hL n) (scalarSmoothingRadius_small d.hL n))))
  rwa [d.scalarOccupationBase_eq_active] at hle

/-- The SAME scalar density constructed by the finite systems has an
unweighted square-integrable spatial weak derivative. No regularity,
positivity lower bound, or convergence of its derivatives is a premise.
The constant belongs to the fixed smooth periodic input, not to the external
family of growing tori. This is not yet classical parabolic smoothness. -/
theorem weakDensity_H1_regular (d : SmoothPeriodicScalarInput) :
    ∃ Q : ℝ × ℝ → ℝ,
      HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q ∧
      Integrable (fun tx => (d.weakDensity tx)^2) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (Q tx)^2) (activePriceMeasure d.T d.L) := by
  obtain ⟨C,hC,hb⟩ := d.weakDensity_unweighted_dual_budget
  have hi := d.weakDensity_active_integrable
  have hb' : BddAbove (range (fun φ : scalarPeriodicTests d.L =>
      -2*(∫ tx, d.weakDensity tx*scalarPeriodicDerivative d.L φ tx ∂activePriceMeasure d.T d.L)-
        (∫ tx, (1:ℝ)*(scalarPeriodicValue d.L φ tx)^2 ∂activePriceMeasure d.T d.L))) := by
    refine ⟨C,?_⟩
    rintro _ ⟨φ,rfl⟩
    simpa only [one_mul,scalarPeriodicValue,Submodule.subtype_apply] using hb φ
  have hmem (φ : scalarPeriodicTests d.L) : MemLp (scalarPeriodicValue d.L φ) 2
      ((activePriceMeasure d.T d.L).withDensity (fun _ => ENNReal.ofReal (1:ℝ))) := by
    apply (memLp_two_iff_integrable_sq φ.property.1.continuous.aestronglyMeasurable).mpr
    apply (integrable_weighted_measure (fun _ : ℝ × ℝ => (1:ℝ)) _ aemeasurable_const
      (ae_of_all _ (fun _ => zero_le_one))).mpr
    simp only [one_mul]
    change Integrable (fun tx => (φ tx)^2) (activePriceMeasure d.T d.L)
    rw [← d.scalarOccupationBase_eq_active]
    exact continuous_rect_integrable d.T d.L (fun t x => (φ (t,x))^2)
      (φ.property.1.continuous.pow 2)
  obtain ⟨Q,hQ,hI,hw,_,_⟩ := distributional_fisher_identification d.weakDensity (fun _ => (1:ℝ))
    (scalarPeriodicValue d.L) (scalarPeriodicDerivative d.L) aemeasurable_const
    (ae_of_all _ (fun _ => zero_le_one)) (integrable_const 1)
    hmem (fun φ => scalar_periodic_product_integrable _ _ _ _ hi
      (scalarPeriodicDerivative_continuous _ φ)) hb'
  obtain ⟨_,_,hq,_⟩ := d.weakDensity_square_budget
  exact ⟨Q,⟨hi,hQ,hw⟩,hq.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl),
    by simpa only [div_one] using hI⟩

end SmoothPeriodicScalarInput
end
end LSV
