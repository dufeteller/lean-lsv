import LSV.ScalarCompactKernel
import LSV.ScalarKernelCommutatorSquare
import LSV.ScalarClassicalMoments

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ScalarPeriodicKernel
variable {L : ℝ}

theorem lipschitz (P : ScalarPeriodicKernel L) (hL : 0<L) :
    ∃ B : NNReal, LipschitzWith B P.value := by
  obtain ⟨C,hC,hb⟩ := P.derivative.bounded hL
  refine ⟨⟨C,hC⟩,lipschitzWith_of_nnnorm_deriv_le
    (P.smooth.differentiable (by simp)) ?_⟩
  intro x
  apply NNReal.coe_le_coe.mp
  change ‖deriv P.value x‖≤C
  simpa only [derivative,Real.norm_eq_abs] using hb x

theorem compact_oscillation_bound (P : ScalarPeriodicKernel L) (hL : 0<L)
    (B : NNReal) (hP : LipschitzWith B P.value) (δ : ℝ) (hδ : 0<δ)
    (hsmall : δ<L/2) (y : ℝ) :
    (∫ x in Icc 0 L, |P.value x-P.value y| *(scalarCompactKernel L δ hL hδ).value (x-y))≤(B:ℝ)*δ := by
  let K := scalarCompactKernel L δ hL hδ
  let f := fun z => |P.value (z+y)-P.value y| *K.value z
  have hp : Function.Periodic f L := by
    intro z
    dsimp [f]
    rw [show z+L+y=(z+y)+L by ring,P.periodic,K.periodic]
  have he : (fun x => |P.value x-P.value y| *K.value (x-y))=(fun x => f (x-y)) := by
    funext x
    simp [f]
  change (∫ x in Icc 0 L, |P.value x-P.value y| *K.value (x-y))≤_
  rw [he,periodic_shift_integral_centered L hL f hp]
  have hc : Continuous f := (((P.smooth.continuous.comp (continuous_id.add continuous_const)).sub
    continuous_const).abs).mul K.smooth.continuous
  have hb : ∀ z∈Icc (-(L/2)) (L/2), f z≤((B:ℝ)*δ)*K.value z := by
    intro z hz
    by_cases hzd : |z|≤δ
    · have hh := hP.dist_le_mul (z+y) y
      simp only [Real.dist_eq,add_sub_cancel_right] at hh
      exact mul_le_mul_of_nonneg_right
        (hh.trans (mul_le_mul_of_nonneg_left hzd B.coe_nonneg))
        (scalarCompactKernel_nonnegative _ _ _ _ z)
    · have hk : K.value z=0 := (scalarCompactKernel_centered L δ hL hδ hsmall z
        (abs_le.mpr hz)).trans (scalarScaledBump_zero δ hδ z (le_of_not_ge hzd))
      simp [f,hk]
  have hi := integral_mono_ae (μ := volume.restrict (Icc (-(L/2)) (L/2))) hc.integrableOn_Icc
    ((K.smooth.continuous.const_mul ((B:ℝ)*δ)).integrableOn_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono (fun z hz => hb z hz))
  rw [integral_const_mul,K.centered_mass hL (scalarCompactKernel_mass _ _ _ _ hsmall),mul_one] at hi
  exact hi

/-- Recovery estimate uniform over all input probability measures. Only the
smooth periodic test is Lipschitz; the input law may be singular. -/
theorem compact_average_test_error (P : ScalarPeriodicKernel L) (hL : 0<L)
    (B : NNReal) (hP : LipschitzWith B P.value) (δ : ℝ) (hδ : 0<δ)
    (hsmall : δ<L/2) (μ : ProbabilityMeasure UnitAddCircle)
    (p : C(UnitAddCircle,ℝ))
    (hp : ∀ z, p z=P.value (L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))) :
    |(∫ x in Icc 0 L, P.value x*(scalarCompactKernel L δ hL hδ).average μ x)-
      (∫ z, p z ∂(μ : Measure UnitAddCircle))|≤(B:ℝ)*δ := by
  let K := scalarCompactKernel L δ hL hδ
  let H := fun w : ℝ × UnitAddCircle => (P.value w.1-p w.2)*K.circleTest w.1 w.2
  let J := fun w : ℝ × UnitAddCircle => P.value w.1*K.circleTest w.1 w.2
  obtain ⟨C,hC,hKC⟩ := K.bounded hL
  obtain ⟨D,hD,hPD⟩ := P.bounded hL
  have hcont : Continuous H := ((P.smooth.continuous.comp continuous_fst).sub
    (p.continuous.comp continuous_snd)).mul K.circleTest_joint_continuous
  have hJcont : Continuous J := (P.smooth.continuous.comp continuous_fst).mul K.circleTest_joint_continuous
  have hH : Integrable H ((volume.restrict (Icc 0 L)).prod (μ : Measure UnitAddCircle)) :=
    (integrable_const ((D+‖p‖)*C)).mono' hcont.aestronglyMeasurable (ae_of_all _ (fun w => by
      dsimp only [H]
      rw [norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add
        (by simpa only [Real.norm_eq_abs] using hPD w.1) (p.norm_coe_le_norm _)))
        (by simpa only [K.circleTest_rep,Real.norm_eq_abs] using hKC _)
        (norm_nonneg _) (by positivity)))
  have hJ : Integrable J ((volume.restrict (Icc 0 L)).prod (μ : Measure UnitAddCircle)) :=
    (integrable_const (D*C)).mono' hJcont.aestronglyMeasurable (ae_of_all _ (fun w => by
      dsimp only [J]
      rw [norm_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hPD w.1)
        (by simpa only [K.circleTest_rep,Real.norm_eq_abs] using hKC _)
        (norm_nonneg _) hD))
  have he (z : UnitAddCircle) : (∫ x in Icc 0 L, J (x,z))-p z=
      ∫ x in Icc 0 L, H (x,z) := by
    have h1 : Integrable (fun x => J (x,z)) (volume.restrict (Icc 0 L)) :=
      (hJcont.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc
    have h2 : Integrable (fun x => p z*K.circleTest x z) (volume.restrict (Icc 0 L)) :=
      (continuous_const.mul (K.circleTest_joint_continuous.comp
        (continuous_id.prodMk continuous_const))).integrableOn_Icc
    have hm : (∫ x in Icc 0 L, p z*K.circleTest x z)=p z := by
      rw [integral_const_mul]
      simp_rw [K.circleTest_rep]
      rw [scalarCompactKernel_shift_mass L δ hL hδ hsmall,mul_one]
    rw [← hm,← integral_sub h1 h2]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by dsimp only [H,J]; ring)
  have hpi : Integrable p (μ : Measure UnitAddCircle) :=
    p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : (∫ x in Icc 0 L, P.value x*K.average μ x)-(∫ z, p z ∂(μ : Measure UnitAddCircle))=
      ∫ z, (∫ x in Icc 0 L, H (x,z)) ∂(μ : Measure UnitAddCircle) := by
    change (∫ x in Icc 0 L, P.value x*(∫ z, K.circleTest x z ∂(μ : Measure UnitAddCircle)))-_=_
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap hJ,← integral_sub hJ.integral_prod_right hpi]
    apply integral_congr_ae
    exact ae_of_all _ he
  change |(∫ x in Icc 0 L, P.value x*K.average μ x)-_|≤_
  rw [heq,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, (∫ x in Icc 0 L, ‖H (x,z)‖) ∂(μ : Measure UnitAddCircle) :=
      (norm_integral_le_integral_norm _).trans (integral_mono_ae
        hH.integral_prod_right.norm hH.norm.integral_prod_right
        (ae_of_all _ (fun z => norm_integral_le_integral_norm _)))
    _ ≤ ∫ _z, (B:ℝ)*δ ∂(μ : Measure UnitAddCircle) := by
      apply integral_mono_ae hH.norm.integral_prod_right (integrable_const _)
      refine ae_of_all _ (fun z => ?_)
      have hh : (fun x => ‖H (x,z)‖)=(fun x =>
          |P.value x-P.value (L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))| *
            K.value (x-L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))) := by
        funext x
        dsimp only [H]
        rw [Real.norm_eq_abs,abs_mul,hp,K.circleTest_rep,
          abs_of_nonneg (scalarCompactKernel_nonnegative _ _ _ _ _)]
      dsimp only
      rw [hh]
      exact P.compact_oscillation_bound hL B hP δ hδ hsmall _
    _ = _ := by simp

end ScalarPeriodicKernel
end
end LSV
