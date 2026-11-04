import LSV.ScalarCompactTestRecovery
import LSV.ScalarWeakConvolution

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ScalarPeriodicKernel
variable {L : ℝ}

/-- Quantitative approximate-identity estimate on the circle. It is uniform
in the evaluation point and uses the Lipschitz constant of the function,
not derivatives of the smoothing kernel. -/
theorem compact_densityConvolution_error (P : ScalarPeriodicKernel L) (hL : 0<L)
    (B : NNReal) (hP : LipschitzWith B P.value) (δ : ℝ) (hδ : 0<δ) (hsmall : δ<L/2)
    (x : ℝ) :
    |(scalarCompactKernel L δ hL hδ).densityConvolution P.value x-P.value x|≤(B:ℝ)*δ := by
  let K := scalarCompactKernel L δ hL hδ
  let F := fun z => (P.value (x-z)-P.value x)*K.value z
  have hper : Function.Periodic F L := by
    intro z
    dsimp [F]
    rw [show x-(z+L)=(x-z)-L by ring,P.periodic.sub_eq,K.periodic]
  have hmass : (∫ y in Icc 0 L, K.value (x-y))=1 :=
    (periodic_reflection_integral_centered L hL K.value K.periodic x).trans
      (K.centered_mass hL (scalarCompactKernel_mass L δ hL hδ hsmall))
  have hcont : Continuous F := ((P.smooth.continuous.comp
    (continuous_const.sub continuous_id)).sub continuous_const).mul K.smooth.continuous
  have he : K.densityConvolution P.value x-P.value x=∫ z in Icc (-(L/2)) (L/2), F z := by
    have i₁ : Integrable (fun y => P.value y*K.value (x-y)) (volume.restrict (Icc 0 L)) :=
      (P.smooth.continuous.mul (K.smooth.continuous.comp (continuous_const.sub continuous_id))).integrableOn_Icc
    have i₂ : Integrable (fun y => P.value x*K.value (x-y)) (volume.restrict (Icc 0 L)) :=
      (continuous_const.mul (K.smooth.continuous.comp (continuous_const.sub continuous_id))).integrableOn_Icc
    have hc : (∫ y in Icc 0 L, P.value x*K.value (x-y))=P.value x := by rw [integral_const_mul,hmass,mul_one]
    change (∫ y in Icc 0 L, P.value y*K.value (x-y))-P.value x=_
    rw [← hc,← integral_sub i₁ i₂]
    have hid : (fun y => P.value y*K.value (x-y)-P.value x*K.value (x-y))=(fun y => F (x-y)) := by
      funext y; dsimp [F]; ring
    rw [hid,periodic_reflection_integral_centered L hL F hper]
  have hb (z : ℝ) (hz : z∈Icc (-(L/2)) (L/2)) : |F z|≤((B:ℝ)*δ)*K.value z := by
    by_cases hzd : |z|≤δ
    · have hh := hP.dist_le_mul (x-z) x
      simp only [Real.dist_eq,sub_sub_cancel_left,abs_neg] at hh
      dsimp [F]
      rw [abs_mul,abs_of_nonneg (scalarCompactKernel_nonnegative L δ hL hδ z)]
      exact mul_le_mul_of_nonneg_right
        (hh.trans (mul_le_mul_of_nonneg_left hzd B.coe_nonneg))
        (scalarCompactKernel_nonnegative L δ hL hδ z)
    · have hk : K.value z=0 := (scalarCompactKernel_centered L δ hL hδ hsmall z
        (abs_le.mpr hz)).trans (scalarScaledBump_zero δ hδ z (le_of_not_ge hzd))
      simp [F,hk]
  change |K.densityConvolution P.value x-P.value x|≤_
  rw [he,← Real.norm_eq_abs]
  have hi := integral_mono_ae (μ := volume.restrict (Icc (-(L/2)) (L/2))) hcont.abs.integrableOn_Icc
    ((K.smooth.continuous.const_mul ((B:ℝ)*δ)).integrableOn_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono (fun z hz => hb z hz))
  rw [integral_const_mul,K.centered_mass hL (scalarCompactKernel_mass _ _ _ _ hsmall),mul_one] at hi
  exact (norm_integral_le_integral_norm _).trans hi

end ScalarPeriodicKernel
end
end LSV
