import LSV.ScalarWeightedOccupation
import LSV.ScalarSmoothedEnergy
import LSV.ScalarKernelCommutatorSquare
import LSV.ScalarCompactDerivativeBudget

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

theorem smoothedFirstOrderError_occupation_sections (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) :
    ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      d.smoothedFirstOrderError K t x=∫ y in Icc 0 d.L,
        ((d.a (t,y)-d.a (t,x))*K.derivative.value (x-y)+d.a (t,y)*K.value (x-y))*d.weakDensity (t,y) := by
  filter_upwards [d.smoothedFlux_occupation_sections K,
    d.smoothedFlux_occupation_sections K.derivative,
    d.smoothedDensity_occupation_sections K.derivative,
    d.weakDensity_compact_integrable.prod_right_ae] with t hK hDK hDq hqi
  filter_upwards [hK,hDK,hDq] with x hKx hDKx hDqx
  have hi (J : ScalarPeriodicKernel d.L) : Integrable
      (fun y => d.a (t,y)*d.weakDensity (t,y)*J.value (x-y)) (volume.restrict (Icc 0 d.L)) := by
    have hc : Continuous (fun y => d.a (t,y)*J.value (x-y)) :=
      (d.smooth_a.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (J.smooth.continuous.comp (continuous_const.sub continuous_id))
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    have hh := hqi.mul_bdd hc.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono (fun y hy => hC y hy))
    convert hh using 1
    funext y
    ring
  have hdi : Integrable (fun y => d.weakDensity (t,y)*K.derivative.value (x-y))
      (volume.restrict (Icc 0 d.L)) := by
    obtain ⟨C,_,hC⟩ := K.derivative.bounded d.hL
    exact hqi.mul_bdd (K.derivative.smooth.continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using hC (x-y)))
  unfold smoothedFirstOrderError
  rw [hKx,hDKx,hDqx,← integral_const_mul,← integral_sub (hi K.derivative) (hdi.const_mul _)]
  have hsub : Integrable (fun y => d.a (t,y)*d.weakDensity (t,y)*K.derivative.value (x-y)-
      d.a (t,x)*(d.weakDensity (t,y)*K.derivative.value (x-y))) (volume.restrict (Icc 0 d.L)) :=
    (hi K.derivative).sub (hdi.const_mul _)
  rw [← integral_add hsub (hi K)]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by dsimp only; ring)

/-- The actual first-order error is controlled in space-time by the same
weak scalar density's square budget, uniformly in the compact kernel radius.
No derivative or score of q is an assumption. -/
theorem compact_firstOrderError_square_budget (d : SmoothPeriodicScalarInput)
    (A : ℝ) (hA : 0≤A) (hPa : ∀ t∈Icc 0 d.T, ∀ y, |d.a (t,y)|≤A)
    (B : NNReal) (hP : ∀ t∈Icc 0 d.T, LipschitzWith B (fun y => d.a (t,y))) :
    ∃ C : ℝ, 0≤C ∧ ∀ δ : ℝ, ∀ hδ : 0<δ, δ<d.L/2 →
      (∫ tx, (d.smoothedFirstOrderError (scalarCompactKernel d.L δ d.hL hδ) tx.1 tx.2)^2
        ∂d.scalarOccupationBase)≤C := by
  obtain ⟨C,hC,hqsi,hqb⟩ := d.weakDensity_square_budget
  have hle : d.scalarOccupationBase≤volume.prod (volume.restrict (Icc 0 d.L)) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hqs := hqsi.mono_measure hle
  have htotal : (∫ tx, (d.weakDensity tx)^2 ∂d.scalarOccupationBase)≤C :=
    (integral_mono_measure hle (ae_of_all _ (fun _ => sq_nonneg _)) hqsi).trans hqb
  let D := ((B:ℝ)*scalarBumpDerivativeMoment+A)^2
  refine ⟨D*C,mul_nonneg (sq_nonneg _) hC,?_⟩
  intro δ hδ hsmall
  let K := scalarCompactKernel d.L δ d.hL hδ
  have hec : Continuous (fun tx : ℝ × ℝ => d.smoothedFirstOrderError K tx.1 tx.2) :=
    ((d.smoothedFlux_joint_continuous K.derivative).sub
      (d.smooth_a.continuous.mul (d.smoothedDensity_joint_continuous K.derivative))).add
      (d.smoothedFlux_joint_continuous K)
  have hei : Integrable (fun tx : ℝ × ℝ => (d.smoothedFirstOrderError K tx.1 tx.2)^2)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
        (fun t x => (d.smoothedFirstOrderError K t x)^2) (hec.pow 2)
  have hb : (fun t => ∫ x in Icc 0 d.L, (d.smoothedFirstOrderError K t x)^2)
      ≤ᵐ[compactTimeMeasure d.T] (fun t => D*(∫ y in Icc 0 d.L, (d.weakDensity (t,y))^2)) := by
    filter_upwards [d.smoothedFirstOrderError_occupation_sections K,
      d.weakDensity_compact_integrable.prod_right_ae,hqs.prod_right_ae,
      ae_restrict_mem measurableSet_Icc] with t ht hti hts htime
    let P : ScalarPeriodicKernel d.L := {
      value := fun y => d.a (t,y)
      smooth := d.smooth_a.comp (contDiff_const.prodMk contDiff_id)
      periodic := d.periodic_a t }
    have he : (∫ x in Icc 0 d.L, (d.smoothedFirstOrderError K t x)^2)=
        ∫ x in Icc 0 d.L, (∫ y in Icc 0 d.L,
          ((P.value y-P.value x)*K.derivative.value (x-y)+P.value y*K.value (x-y))*d.weakDensity (t,y))^2 :=
      integral_congr_ae (ht.mono (fun x hx => congrArg (fun u : ℝ => u^2) hx))
    rw [he]
    exact K.firstOrder_kernel_square P d.hL (scalarCompactKernel_nonnegative _ _ _ _)
      (scalarCompactKernel_mass _ _ _ _ hsmall) A hA (hPa t htime) B (hP t htime)
      scalarBumpDerivativeMoment scalarBumpDerivativeMoment_nonnegative
      (scalarCompactKernel_derivative_budget _ _ _ _ hsmall) _ hti hts
  have hi := integral_mono_ae hei.integral_prod_left
    (hqs.integral_prod_left.const_mul D) hb
  rw [integral_const_mul,← integral_prod _ hqs,← integral_prod _ hei] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left htotal (sq_nonneg _))

end SmoothPeriodicScalarInput
end
end LSV
