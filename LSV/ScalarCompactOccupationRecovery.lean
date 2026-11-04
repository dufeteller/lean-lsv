import LSV.ScalarCompactTestRecovery
import LSV.ScalarWeightedOccupation
import LSV.ScalarPrimitiveParabolicBudgets
import LSV.ScalarPeriodicWeakDerivative

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Compactly supported regularization radii, strictly below half a period. -/
def scalarSmoothingRadius (L : ℝ) (n : ℕ) : ℝ := L/(4*((n:ℝ)+1))

theorem scalarSmoothingRadius_pos {L : ℝ} (hL : 0<L) (n : ℕ) :
    0<scalarSmoothingRadius L n := by unfold scalarSmoothingRadius; positivity

theorem scalarSmoothingRadius_small {L : ℝ} (hL : 0<L) (n : ℕ) :
    scalarSmoothingRadius L n<L/2 := by
  unfold scalarSmoothingRadius
  apply (div_lt_iff₀ (show 0<4*((n:ℝ)+1) by positivity)).mpr
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
  nlinarith

theorem scalarSmoothingRadius_tendsto (L : ℝ) :
    Tendsto (scalarSmoothingRadius L) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := L/4)).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  convert h using 1
  · funext n
    simp only [scalarSmoothingRadius,div_eq_mul_inv,mul_inv_rev,one_mul]
    ring
  · simp

/-- Spatial Lipschitz constants of smooth periodic tests can be made common
over a fixed compact time interval. No regularity of a density is involved. -/
theorem smooth_periodic_cylinder_lipschitz (T L : ℝ) (hL : 0<L)
    (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ t, Function.Periodic (fun x => F (t,x)) L) :
    ∃ B : NNReal, ∀ t∈Icc 0 T, LipschitzWith B (fun x => F (t,x)) := by
  have hD := (smooth_partialY F hF).continuous
  have hper := partialY_spatial_periodic F hF L hp
  have hpp : ∀ t, Function.Periodic (fun x => 1+|partialY F (t,x)|) L := by
    intro t x
    dsimp only
    rw [show partialY F (t,x+L)=partialY F (t,x) from hper t x]
  obtain ⟨_,D,_,hDp,hDb⟩ := positive_periodic_cylinder_bounds T L hL
    (fun tx => 1+|partialY F tx|) (continuous_const.add hD.abs)
    (fun t _ x => by positivity) hpp
  refine ⟨⟨D,hDp.le⟩,?_⟩
  intro t ht
  apply lipschitzWith_of_nnnorm_deriv_le
    ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
  intro x
  apply NNReal.coe_le_coe.mp
  change ‖deriv (fun y => F (t,y)) x‖≤D
  rw [(smooth_slice_derivative_y F hF t x).deriv,Real.norm_eq_abs]
  linarith [(hDb t ht x).2]

namespace SmoothPeriodicScalarInput

theorem scalarOccupationBase_eq_active (d : SmoothPeriodicScalarInput) :
    d.scalarOccupationBase=activePriceMeasure d.T d.L := by
  unfold scalarOccupationBase compactTimeMeasure activePriceMeasure activeTimeMeasure
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem compact_test_integral_error (d : SmoothPeriodicScalarInput)
    (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ t, Function.Periodic (fun x => F (t,x)) d.L)
    (B : NNReal) (hLip : ∀ t∈Icc 0 d.T, LipschitzWith B (fun x => F (t,x)))
    (δ : ℝ) (hδ : 0<δ) (hsmall : δ<d.L/2) :
    let K := scalarCompactKernel d.L δ d.hL hδ
    |(∫ tx, d.smoothedDensity K tx.1 tx.2*F tx ∂d.scalarOccupationBase)-
      (∫ tx, d.weakDensity tx*F tx ∂d.scalarOccupationBase)|≤d.T*(B:ℝ)*δ := by
  let K := scalarCompactKernel d.L δ d.hL hδ
  let G := scalarCircleField d.L F hp
  have hG : Continuous G := scalarCircleField_continuous d.L F hF.continuous hp
  let f : ℝ → C(UnitAddCircle,ℝ) := fun t =>
    ⟨fun z => G (t,z),hG.comp (continuous_const.prodMk continuous_id)⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f hG
  have hcont : Continuous (fun t => ∫ z, G (t,z) ∂(d.weakLaw t : Measure UnitAddCircle)) :=
    continuous_circle_probability_pairing d.weakLaw d.weakLaw_continuous f hf
  have hqF : Integrable (fun tx => d.weakDensity tx*F tx) d.scalarOccupationBase := by
    rw [d.scalarOccupationBase_eq_active]
    exact scalar_periodic_product_integrable _ _ _ _ d.weakDensity_active_integrable hF.continuous
  have hGq : Integrable (fun tx => d.weakDensity tx*G (d.scalarCirclePoint tx))
      d.scalarOccupationBase := by
    have he (tx : ℝ × ℝ) : G (d.scalarCirclePoint tx)=F tx :=
      scalarCircleField_coe d.L d.hL F hp tx.1 tx.2
    simpa only [he] using hqF
  have htransfer := d.scalar_timeLaw_integral_transfer G hG.measurable hGq
  have he (tx : ℝ × ℝ) : G (d.scalarCirclePoint tx)=F tx :=
    scalarCircleField_coe d.L d.hL F hp tx.1 tx.2
  simp_rw [he] at htransfer
  have hi : Integrable (fun tx : ℝ × ℝ => d.smoothedDensity K tx.1 tx.2*F tx)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
        (fun t x => d.smoothedDensity K t x*F (t,x))
        ((d.smoothedDensity_joint_continuous K).mul hF.continuous)
  have hb (t : ℝ) (ht : t∈Icc 0 d.T) :
      |(∫ x in Icc 0 d.L, d.smoothedDensity K t x*F (t,x))-
        (∫ z, G (t,z) ∂(d.weakLaw t : Measure UnitAddCircle))|≤(B:ℝ)*δ := by
    let P : ScalarPeriodicKernel d.L := ⟨fun x => F (t,x),
      hF.comp (contDiff_const.prodMk contDiff_id),hp t⟩
    have hh := P.compact_average_test_error d.hL B (hLip t ht) δ hδ hsmall
      (d.weakLaw t) (f t) (fun z => scalarCircleField_rep d.L F hp (t,z))
    change |(∫ x in Icc 0 d.L, F (t,x)*d.smoothedDensity K t x)-
      (∫ z, G (t,z) ∂(d.weakLaw t : Measure UnitAddCircle))|≤(B:ℝ)*δ at hh
    simpa only [mul_comm] using hh
  change |(∫ tx, d.smoothedDensity K tx.1 tx.2*F tx ∂d.scalarOccupationBase)-_|≤_
  rw [← htransfer]
  unfold scalarOccupationBase at hi ⊢
  rw [integral_prod _ hi,← integral_sub hi.integral_prod_left hcont.integrableOn_Icc,
    ← Real.norm_eq_abs]
  have hnorm := norm_integral_le_of_norm_le_const
    (μ := compactTimeMeasure d.T)
    (f := fun t => (∫ x in Icc 0 d.L, d.smoothedDensity K t x*F (t,x))-
      (∫ z, G (t,z) ∂(d.weakLaw t : Measure UnitAddCircle)))
    (C := (B:ℝ)*δ)
    ((ae_restrict_mem measurableSet_Icc).mono (fun t ht => by
      simpa only [Real.norm_eq_abs] using hb t ht))
  simpa [compactTimeMeasure,Real.volume_Icc,ENNReal.toReal_ofReal d.hT.le,
    max_eq_left d.hT.le,mul_assoc,mul_comm,mul_left_comm] using hnorm

/-- Tested convergence to the SAME occupation density, obtained directly
from recovery of its law. No convergence or regularity of q is assumed. -/
theorem compact_test_integral_tendsto (d : SmoothPeriodicScalarInput)
    (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ t, Function.Periodic (fun x => F (t,x)) d.L) :
    Tendsto (fun n => ∫ tx,
      d.smoothedDensity (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
        d.hL (scalarSmoothingRadius_pos d.hL n)) tx.1 tx.2*F tx ∂d.scalarOccupationBase)
      atTop (𝓝 (∫ tx, d.weakDensity tx*F tx ∂d.scalarOccupationBase)) := by
  obtain ⟨B,hB⟩ := smooth_periodic_cylinder_lipschitz d.T d.L d.hL F hF hp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => by
      simpa only [Real.norm_eq_abs] using d.compact_test_integral_error F hF hp B hB
        (scalarSmoothingRadius d.L n) (scalarSmoothingRadius_pos d.hL n)
        (scalarSmoothingRadius_small d.hL n))
  simpa using (tendsto_const_nhds (x := d.T*(B:ℝ))).mul (scalarSmoothingRadius_tendsto d.L)

end SmoothPeriodicScalarInput
end
end LSV
