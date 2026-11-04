import LSV.ScalarSecondEnergy

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarDerivativeTest (L : ℝ) (φ : scalarPeriodicTests L) : scalarPeriodicTests L :=
  ⟨scalarPeriodicDerivative L φ,smooth_partialY _ φ.property.1,
    partialY_spatial_periodic _ φ.property.1 L φ.property.2⟩

/-- Abstract passage from the bounded quadratic dual to a genuine periodic
weak derivative in L2. This can be iterated on already constructed derivatives. -/
theorem scalar_weak_derivative_of_square_dual (T L : ℝ) (f : ℝ × ℝ → ℝ)
    (hi : Integrable f (activePriceMeasure T L))
    (hb : BddAbove (range (fun φ : scalarPeriodicTests L =>
      -2*(∫ tx, f tx*scalarPeriodicDerivative L φ tx ∂activePriceMeasure T L)-
        (∫ tx, (φ tx)^2 ∂activePriceMeasure T L)))) :
    ∃ G : ℝ × ℝ → ℝ, HasScalarPeriodicWeakDerivative T L f G ∧
      Integrable (fun tx => (G tx)^2) (activePriceMeasure T L) := by
  have hm (φ : scalarPeriodicTests L) : MemLp (scalarPeriodicValue L φ) 2
      ((activePriceMeasure T L).withDensity (fun _ => ENNReal.ofReal (1:ℝ))) := by
    apply (memLp_two_iff_integrable_sq φ.property.1.continuous.aestronglyMeasurable).mpr
    apply (integrable_weighted_measure (fun _ : ℝ × ℝ => (1:ℝ)) _ aemeasurable_const
      (ae_of_all _ (fun _ => zero_le_one))).mpr
    simp only [one_mul]
    have h := scalar_periodic_product_integrable T L (fun _ => (1:ℝ))
      (fun tx => (φ tx)^2) (integrable_const 1) (φ.property.1.continuous.pow 2)
    simpa only [one_mul] using h
  have hb' : BddAbove (range (fun φ : scalarPeriodicTests L =>
      -2*(∫ tx, f tx*scalarPeriodicDerivative L φ tx ∂activePriceMeasure T L)-
        (∫ tx, (1:ℝ)*(scalarPeriodicValue L φ tx)^2 ∂activePriceMeasure T L))) := by
    simpa only [one_mul,scalarPeriodicValue,Submodule.subtype_apply] using hb
  obtain ⟨G,hG,hG2,hw,_,_⟩ := distributional_fisher_identification f (fun _ => (1:ℝ))
    (scalarPeriodicValue L) (scalarPeriodicDerivative L) aemeasurable_const
    (ae_of_all _ (fun _ => zero_le_one)) (integrable_const 1) hm
    (fun φ => scalar_periodic_product_integrable T L f _ hi (scalarPeriodicDerivative_continuous L φ)) hb'
  exact ⟨G,⟨hi,hG,hw⟩,by simpa only [div_one] using hG2⟩

namespace SmoothPeriodicScalarInput

theorem compact_derivative_test_tendsto (d : SmoothPeriodicScalarInput)
    (Q : ℝ × ℝ → ℝ) (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (φ : scalarPeriodicTests d.L) :
    Tendsto (fun n => ∫ tx,
      d.smoothedDensity (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
        d.hL (scalarSmoothingRadius_pos d.hL n)).derivative tx.1 tx.2*φ tx ∂d.scalarOccupationBase)
      atTop (𝓝 (∫ tx, Q tx*φ tx ∂d.scalarOccupationBase)) := by
  have he := d.compact_test_integral_tendsto (scalarPeriodicDerivative d.L φ)
    (smooth_partialY _ φ.property.1) (partialY_spatial_periodic _ φ.property.1 d.L φ.property.2)
  have hlim := hQ.2.2 φ
  rw [← d.scalarOccupationBase_eq_active] at hlim
  have heq (n : ℕ) : (∫ tx,
      d.smoothedDensity (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
        d.hL (scalarSmoothingRadius_pos d.hL n)).derivative tx.1 tx.2*φ tx ∂d.scalarOccupationBase)=
      -(∫ tx, d.smoothedDensity (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
        d.hL (scalarSmoothingRadius_pos d.hL n)) tx.1 tx.2*scalarPeriodicDerivative d.L φ tx
        ∂d.scalarOccupationBase) := by
    have h := d.smoothed_periodic_ibp (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
      d.hL (scalarSmoothingRadius_pos d.hL n)) φ
    linarith
  simp_rw [heq,hlim]
  exact he.neg

theorem weakDensity_second_dual_budget (d : SmoothPeriodicScalarInput)
    (Q : ℝ × ℝ → ℝ) (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q) :
    ∃ C : ℝ, 0≤C ∧ ∀ φ : scalarPeriodicTests d.L,
      -2*(∫ tx, Q tx*scalarPeriodicDerivative d.L φ tx ∂activePriceMeasure d.T d.L)-
        (∫ tx, (φ tx)^2 ∂activePriceMeasure d.T d.L)≤C := by
  obtain ⟨C,hC,hb⟩ := d.compact_smoothed_second_square_uniform
  refine ⟨C,hC,?_⟩
  intro φ
  have he := d.compact_derivative_test_tendsto Q hQ (scalarDerivativeTest d.L φ)
  have he' := (he.const_mul (-2)).sub_const (∫ tx, (φ tx)^2 ∂d.scalarOccupationBase)
  have hle := le_of_tendsto he' (Eventually.of_forall (fun n =>
    (d.smoothed_gradient_dual_le
      (scalarCompactKernel d.L (scalarSmoothingRadius d.L n) d.hL
        (scalarSmoothingRadius_pos d.hL n)).derivative φ).trans
      (hb _ (scalarSmoothingRadius_pos d.hL n) (scalarSmoothingRadius_small d.hL n))))
  rw [d.scalarOccupationBase_eq_active] at hle
  exact hle

/-- Two spatial weak derivatives of the SAME actually constructed density.
The second derivative is obtained by a fresh energy estimate, not assumed
in order to justify differentiating the equation. Constants are fixed-torus. -/
theorem weakDensity_H2_regular (d : SmoothPeriodicScalarInput) :
    ∃ Q R : ℝ × ℝ → ℝ,
      HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q ∧
      HasScalarPeriodicWeakDerivative d.T d.L Q R ∧
      Integrable (fun tx => (d.weakDensity tx)^2) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (Q tx)^2) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (R tx)^2) (activePriceMeasure d.T d.L) := by
  obtain ⟨Q,hQ,hq2,hQ2⟩ := d.weakDensity_H1_regular
  obtain ⟨C,_,hb⟩ := d.weakDensity_second_dual_budget Q hQ
  obtain ⟨R,hR,hR2⟩ := scalar_weak_derivative_of_square_dual d.T d.L Q hQ.2.1
    ⟨C,by rintro _ ⟨φ,rfl⟩; exact hb φ⟩
  exact ⟨Q,R,hQ,hR,hq2,hQ2,hR2⟩

end SmoothPeriodicScalarInput
end
end LSV
