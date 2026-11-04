import LSV.ScalarPeriodicSmoothing
import LSV.PeriodicGaussianTestIdentity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def standardGaussianAbsMoment : ℝ := ∫ z : ℝ, |z| ∂gaussianReal 0 1

theorem standardGaussianAbsMoment_nonnegative : 0≤standardGaussianAbsMoment :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem standardGaussianAbs_integrable : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := by
  have hi : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
  exact hi.abs

namespace ScalarPeriodicKernel
variable {L : ℝ}

/-- The periodized Gaussian gives the same first-moment oscillation bound
as the Gaussian on the line. The constant is independent of the period. -/
theorem gaussian_oscillation_bound (P : ScalarPeriodicKernel L) (hL : 0<L)
    (B : NNReal) (hP : LipschitzWith B P.value) (ε c : ℝ) (he : 0<ε) :
    (∫ x in Icc 0 L, |P.value c-P.value x| *periodicGaussian L ε (x-c))≤
      (B:ℝ)*Real.sqrt ε*standardGaussianAbsMoment := by
  have hp : Function.Periodic (fun x => |P.value c-P.value x|) L := by
    intro x
    change |P.value c-P.value (x+L)|=_
    rw [P.periodic]
  rw [periodicGaussian_test_standard L ε c hL he (fun x => |P.value c-P.value x|)
    (continuous_const.sub P.smooth.continuous).abs hp]
  have hb (z : ℝ) : |P.value c-P.value (c+Real.sqrt ε*z)|≤(B:ℝ)*Real.sqrt ε*|z| := by
    have hh := hP.dist_le_mul c (c+Real.sqrt ε*z)
    simpa only [Real.dist_eq,sub_add_cancel_left,abs_neg,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg ε),mul_assoc] using hh
  have hbound : Integrable (fun z : ℝ => (B:ℝ)*Real.sqrt ε*|z|) (gaussianReal 0 1) :=
    standardGaussianAbs_integrable.const_mul _
  have hi : Integrable (fun z : ℝ => |P.value c-P.value (c+Real.sqrt ε*z)|)
      (gaussianReal 0 1) := hbound.mono'
    ((continuous_const.sub (P.smooth.continuous.comp (by fun_prop))).abs.aestronglyMeasurable)
    (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_abs] using hb z))
  calc
    _ ≤ ∫ z : ℝ, (B:ℝ)*Real.sqrt ε*|z| ∂gaussianReal 0 1 :=
      integral_mono_ae hi hbound (ae_of_all _ hb)
    _ = _ := integral_const_mul _ _

/-- Generic measure commutator. No density, score or lower density bound
is needed. The physical coefficient is a smooth periodic function P. -/
theorem gaussian_commutator_L1_bound (P : ScalarPeriodicKernel L) (hL : 0<L)
    (B : NNReal) (hP : LipschitzWith B P.value) (ε : ℝ) (he : 0<ε)
    (μ : ProbabilityMeasure UnitAddCircle) (p : C(UnitAddCircle,ℝ))
    (hp : ∀ z, p z=P.value (L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))) :
    let K := gaussian L ε hL he
    (∫ x in Icc 0 L, |K.weightedAverage μ p x-P.value x*K.average μ x|)≤
      (B:ℝ)*Real.sqrt ε*standardGaussianAbsMoment := by
  let K := gaussian L ε hL he
  let H : ℝ × UnitAddCircle → ℝ := fun w => (p w.2-P.value w.1)*K.circleTest w.1 w.2
  have hH : Continuous H := ((p.continuous.comp continuous_snd).sub
    (P.smooth.continuous.comp continuous_fst)).mul K.circleTest_joint_continuous
  obtain ⟨CP,hCP0,hCP⟩ := P.bounded hL
  obtain ⟨CK,hCK0,hCK⟩ := K.bounded hL
  have hb (w : ℝ × UnitAddCircle) : ‖H w‖≤(‖p‖+CP)*CK := by
    change ‖(p w.2-P.value w.1)*K.circleTest w.1 w.2‖≤_
    rw [norm_mul]
    apply mul_le_mul ((norm_sub_le _ _).trans (add_le_add (p.norm_coe_le_norm w.2)
      (by simpa only [Real.norm_eq_abs] using hCP w.1)))
      (by simpa only [K.circleTest_rep,Real.norm_eq_abs] using hCK (w.1-L*(AddCircle.equivIco (1:ℝ) 0 w.2 : ℝ)))
      (norm_nonneg _) (by positivity)
  have hi : Integrable H ((volume.restrict (Icc 0 L)).prod (μ : Measure UnitAddCircle)) :=
    (integrable_const _).mono' hH.aestronglyMeasurable (ae_of_all _ hb)
  have heq (x : ℝ) : K.weightedAverage μ p x-P.value x*K.average μ x=
      ∫ z, H (x,z) ∂(μ : Measure UnitAddCircle) := by
    have i1 : Integrable (fun z => p z*K.circleTest x z) (μ : Measure UnitAddCircle) :=
      (p.continuous.mul (K.circleTest x).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun z => P.value x*K.circleTest x z) (μ : Measure UnitAddCircle) :=
      ((K.circleTest x).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    unfold weightedAverage average
    rw [← integral_const_mul,← integral_sub i1 i2]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by dsimp [H]; ring)
  change (∫ x in Icc 0 L, |K.weightedAverage μ p x-P.value x*K.average μ x|)≤_
  simp_rw [heq,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in Icc 0 L, ∫ z, ‖H (x,z)‖ ∂(μ : Measure UnitAddCircle) :=
      integral_mono_ae hi.integral_prod_left.norm hi.norm.integral_prod_left
        (ae_of_all _ (fun x => norm_integral_le_integral_norm _))
    _ = ∫ z, (∫ x in Icc 0 L, ‖H (x,z)‖) ∂(μ : Measure UnitAddCircle) :=
      integral_integral_swap hi.norm
    _ ≤ ∫ _z, (B:ℝ)*Real.sqrt ε*standardGaussianAbsMoment ∂(μ : Measure UnitAddCircle) := by
      apply integral_mono_ae hi.norm.integral_prod_right (integrable_const _)
      refine ae_of_all _ (fun z => ?_)
      have heH : (fun x => ‖H (x,z)‖)=(fun x =>
          |P.value (L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))-P.value x| *
            periodicGaussian L ε (x-L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))) := by
        funext x
        dsimp only [H]
        rw [Real.norm_eq_abs,abs_mul,hp,K.circleTest_rep]
        dsimp only [K,gaussian]
        rw [abs_of_pos (periodicGaussian_positive L ε hL he _)]
      dsimp only
      rw [heH]
      exact P.gaussian_oscillation_bound hL B hP ε _ he
    _ = _ := by simp

end ScalarPeriodicKernel
end
end LSV
