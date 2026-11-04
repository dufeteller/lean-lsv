import LSV.ScalarCompactFluxRecovery
import LSV.ScalarSmoothedTimeTests
import LSV.ScalarParabolicL2

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Weak time derivative on the open cylinder. Tests are arbitrary smooth
space-time functions periodic in space and vanishing at the two time ends.
In particular this includes every smooth test compactly supported in time. -/
def HasScalarPeriodicWeakTimeDerivative (T L : ℝ) (q D : ℝ × ℝ → ℝ) : Prop :=
  Integrable q (activePriceMeasure T L) ∧ Integrable D (activePriceMeasure T L) ∧
    ∀ φ : scalarPeriodicTests L, (∀ x, φ (0,x)=0) → (∀ x, φ (T,x)=0) →
      (∫ tx, D tx*φ tx ∂activePriceMeasure T L)=
        -(∫ tx, q tx*partialX (φ : ℝ × ℝ → ℝ) tx ∂activePriceMeasure T L)

namespace SmoothPeriodicScalarInput

/-- The constructed density satisfies the equation on ALL smooth space-time
tests with zero temporal boundary values. No separable-test density theorem
or extra solution regularity is being assumed: spatial smoothing is removed
from the exact smoothed equation, retaining its coefficient commutator. -/
theorem weakDensity_full_time_test_equation (d : SmoothPeriodicScalarInput)
    (φ : scalarPeriodicTests d.L) (h0 : ∀ x, φ (0,x)=0) (hT : ∀ x, φ (d.T,x)=0) :
    (∫ tx, d.weakDensity tx*partialX (φ : ℝ × ℝ → ℝ) tx ∂activePriceMeasure d.T d.L)+
    (∫ tx, (d.a tx*d.weakDensity tx)*scalarForwardTest φ tx ∂activePriceMeasure d.T d.L)=0 := by
  have hq := d.compact_test_integral_tendsto (partialX (φ : ℝ × ℝ → ℝ))
    (smooth_partialX _ φ.property.1) (partialX_spatial_periodic _ φ.property.1 d.L φ.property.2)
  have hA := d.compact_flux_test_integral_tendsto (scalarForwardTest φ)
    (scalarForwardTest_smooth _ φ.property.1) (scalarForwardTest_periodic d.L φ)
  have he := hq.add hA
  have hz : Tendsto (fun n =>
      (∫ tx, d.smoothedDensity (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
        d.hL (scalarSmoothingRadius_pos d.hL n)) tx.1 tx.2*partialX (φ : ℝ × ℝ → ℝ) tx ∂d.scalarOccupationBase)+
      (∫ tx, d.smoothedFlux (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
        d.hL (scalarSmoothingRadius_pos d.hL n)) tx.1 tx.2*scalarForwardTest φ tx ∂d.scalarOccupationBase))
      atTop (𝓝 0) := by
    have h := fun n => d.smoothed_time_test_equation
      (scalarCompactKernel d.L (scalarSmoothingRadius d.L n) d.hL (scalarSmoothingRadius_pos d.hL n)) φ h0 hT
    simp_rw [h]
    exact tendsto_const_nhds
  rw [← d.scalarOccupationBase_eq_active]
  exact tendsto_nhds_unique he hz

theorem scalarParabolicRhs_weak_generator (d : SmoothPeriodicScalarInput)
    (Q R : ℝ × ℝ → ℝ)
    (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (hR : HasScalarPeriodicWeakDerivative d.T d.L Q R)
    (φ : scalarPeriodicTests d.L) :
    (∫ tx, d.scalarParabolicRhs Q R tx*φ tx ∂activePriceMeasure d.T d.L)=
      ∫ tx, (d.a tx*d.weakDensity tx)*scalarForwardTest φ tx ∂activePriceMeasure d.T d.L := by
  let A := fun tx => d.a tx*d.weakDensity tx
  let B := fun tx => d.a tx*Q tx+partialY d.a tx*d.weakDensity tx
  let F := partialY (φ : ℝ × ℝ → ℝ)
  let G := partialY (partialY (φ : ℝ × ℝ → ℝ))
  have hAB := scalar_periodic_weak_product d.T d.L _ Q d.a hQ d.smooth_a d.periodic_a
  have h₁ := hAB.2.2 (scalarDerivativeTest d.L φ)
  change (∫ tx, B tx*F tx ∂activePriceMeasure d.T d.L)=
    -(∫ tx, A tx*G tx ∂activePriceMeasure d.T d.L) at h₁
  have h₂ := (d.scalarParabolicCurrent_weak_derivative Q R hQ hR).2.2 φ
  have iAF := scalar_periodic_product_integrable d.T d.L A F hAB.1 (smooth_partialY _ φ.property.1).continuous
  have iBF := scalar_periodic_product_integrable d.T d.L B F hAB.2.1 (smooth_partialY _ φ.property.1).continuous
  have iAG := scalar_periodic_product_integrable d.T d.L A G hAB.1
    (smooth_partialY _ (smooth_partialY _ φ.property.1)).continuous
  have hcur : (∫ tx, d.scalarParabolicCurrent Q tx*scalarPeriodicDerivative d.L φ tx
      ∂activePriceMeasure d.T d.L)=
      ((∫ tx, B tx*F tx ∂activePriceMeasure d.T d.L)+
       (∫ tx, A tx*F tx ∂activePriceMeasure d.T d.L))/2 := by
    rw [← integral_add iBF iAF,← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun tx => by dsimp [scalarParabolicCurrent,A,B,F,scalarPeriodicDerivative,partialY]; ring)
  have hgen : (∫ tx, A tx*scalarForwardTest φ tx ∂activePriceMeasure d.T d.L)=
      ((∫ tx, A tx*G tx ∂activePriceMeasure d.T d.L)-
       (∫ tx, A tx*F tx ∂activePriceMeasure d.T d.L))/2 := by
    rw [← integral_sub iAG iAF,← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun tx => by dsimp [F,G,scalarForwardTest]; ring)
  rw [h₂,hcur,h₁,hgen]
  ring

theorem weakDensity_time_derivative (d : SmoothPeriodicScalarInput)
    (Q R : ℝ × ℝ → ℝ)
    (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (hR : HasScalarPeriodicWeakDerivative d.T d.L Q R) :
    HasScalarPeriodicWeakTimeDerivative d.T d.L d.weakDensity (d.scalarParabolicRhs Q R) := by
  refine ⟨hQ.1,(d.scalarParabolicCurrent_weak_derivative Q R hQ hR).2.1,?_⟩
  intro φ h0 hT
  rw [d.scalarParabolicRhs_weak_generator Q R hQ hR φ]
  linarith [d.weakDensity_full_time_test_equation φ h0 hT]

/-- Closed fixed-torus parabolic regularity of the ACTUAL constructed scalar
density: two spatial weak derivatives and one temporal weak derivative in L2.
No density regularity, convergence or positivity lower bound is an input.
The constants may depend on this smooth torus; this is not yet a construction
of a classical strictly positive SmoothPeriodicScalarCurve. -/
theorem weakDensity_parabolic_H2 (d : SmoothPeriodicScalarInput) :
    ∃ Q R : ℝ × ℝ → ℝ,
      HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q ∧
      HasScalarPeriodicWeakDerivative d.T d.L Q R ∧
      HasScalarPeriodicWeakTimeDerivative d.T d.L d.weakDensity (d.scalarParabolicRhs Q R) ∧
      Integrable (fun tx => (d.weakDensity tx)^2) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (Q tx)^2) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (R tx)^2) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (d.scalarParabolicRhs Q R tx)^2) (activePriceMeasure d.T d.L) := by
  obtain ⟨Q,R,hQ,hR,hq2,hQ2,hR2⟩ := d.weakDensity_H2_regular
  exact ⟨Q,R,hQ,hR,d.weakDensity_time_derivative Q R hQ hR,hq2,hQ2,hR2,
    d.scalarParabolicRhs_square_integrable Q R hQ hR hq2 hQ2 hR2⟩

end SmoothPeriodicScalarInput
end
end LSV
