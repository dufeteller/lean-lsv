import LSV.ScalarPeriodicSmoothing
import LSV.PeriodicGaussianTestIdentity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ScalarPeriodicKernel

/-- Testing the smoothed law is exactly adding a Gaussian noise on the
circle. This identity applies even when the input law has no density. -/
theorem gaussian_average_test_identity (L ε : ℝ) (hL : 0<L) (he : 0<ε)
    (μ : ProbabilityMeasure UnitAddCircle) (h : C(UnitAddCircle,ℝ)) :
    (∫ x in Icc 0 L, h ((x/L : ℝ) : UnitAddCircle)*(gaussian L ε hL he).average μ x)=
      ∫ w : UnitAddCircle × ℝ, h (w.1+((Real.sqrt ε*w.2/L : ℝ) : UnitAddCircle))
        ∂(μ : Measure UnitAddCircle).prod (gaussianReal 0 1) := by
  let K := gaussian L ε hL he
  let f : ℝ → ℝ := fun x => h ((x/L : ℝ) : UnitAddCircle)
  have hf : Continuous f := h.continuous.comp (continuous_quotient_mk'.comp (continuous_id.div_const L))
  have hp : Function.Periodic f L := by
    intro x
    dsimp [f]
    rw [add_div,div_self hL.ne']
    simp
  obtain ⟨C,_,hC⟩ := K.bounded hL
  have hi : Integrable (fun w : ℝ × UnitAddCircle => f w.1*K.circleTest w.1 w.2)
      ((volume.restrict (Icc 0 L)).prod (μ : Measure UnitAddCircle)) := by
    apply (integrable_const (‖h‖*C)).mono'
      ((hf.comp continuous_fst).mul K.circleTest_joint_continuous).aestronglyMeasurable
    exact ae_of_all _ (fun w => by
      change ‖f w.1*K.circleTest w.1 w.2‖≤_
      rw [norm_mul]
      exact mul_le_mul (h.norm_coe_le_norm _) (by
        simpa only [K.circleTest_rep,Real.norm_eq_abs] using hC (w.1-L*(AddCircle.equivIco (1:ℝ) 0 w.2 : ℝ)))
        (norm_nonneg _) (norm_nonneg _))
  have hj : Integrable (fun w : UnitAddCircle × ℝ =>
      h (w.1+((Real.sqrt ε*w.2/L : ℝ) : UnitAddCircle)))
      ((μ : Measure UnitAddCircle).prod (gaussianReal 0 1)) := by
    apply (integrable_const ‖h‖).mono'
      (h.continuous.comp (continuous_fst.add
        (continuous_quotient_mk'.comp ((continuous_const.mul continuous_snd).div_const L)))).aestronglyMeasurable
    exact ae_of_all _ (fun w => h.norm_coe_le_norm _)
  change (∫ x in Icc 0 L, f x*(∫ z, K.circleTest x z ∂(μ : Measure UnitAddCircle)))=_
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi,integral_prod _ hj]
  apply integral_congr_ae
  refine ae_of_all _ (fun z => ?_)
  simp_rw [K.circleTest_rep]
  change (∫ x in Icc 0 L, f x*periodicGaussian L ε
    (x-L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)))=_
  rw [periodicGaussian_test_standard L ε _ hL he f hf hp]
  apply integral_congr_ae
  refine ae_of_all _ (fun u => ?_)
  dsimp only [f]
  congr 1
  rw [add_div,mul_div_cancel_left₀ _ hL.ne']
  simp

/-- Recovery of the original law against every continuous circle test.
The convergence is proved, rather than included in the smoothing data. -/
theorem gaussian_average_test_tendsto (L : ℝ) (hL : 0<L)
    (ε : ℕ → ℝ) (he : ∀ n, 0<ε n) (hε : Tendsto ε atTop (𝓝 0))
    (μ : ProbabilityMeasure UnitAddCircle) (h : C(UnitAddCircle,ℝ)) :
    Tendsto (fun n => ∫ x in Icc 0 L,
      h ((x/L : ℝ) : UnitAddCircle)*(gaussian L (ε n) hL (he n)).average μ x)
      atTop (𝓝 (∫ z, h z ∂(μ : Measure UnitAddCircle))) := by
  have hs : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hε
  have ht := tendsto_integral_of_dominated_convergence
    (μ := (μ : Measure UnitAddCircle).prod (gaussianReal 0 1)) (fun _ => ‖h‖)
    (F := fun n (w : UnitAddCircle × ℝ) => h (w.1+((Real.sqrt (ε n)*w.2/L : ℝ) : UnitAddCircle)))
    (f := fun w => h w.1)
    (fun n => (h.continuous.comp (continuous_fst.add
      (continuous_quotient_mk'.comp ((continuous_const.mul continuous_snd).div_const L)))).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (fun w => h.norm_coe_le_norm _)) ?_
  · simp_rw [gaussian_average_test_identity]
    simpa [integral_fun_fst,Measure.real] using ht
  · refine ae_of_all _ (fun w => ?_)
    apply h.continuous.tendsto w.1 |>.comp
    have hz := (continuous_quotient_mk' : Continuous (fun x : ℝ => (x : UnitAddCircle))).tendsto 0
    change Tendsto (fun x : ℝ => (x : UnitAddCircle)) (𝓝 0) (𝓝 (0:UnitAddCircle)) at hz
    have hzero : Tendsto (fun n => Real.sqrt (ε n)*w.2/L) atTop (𝓝 0) := by
      simpa using (hs.mul_const w.2).div_const L
    have hw : Tendsto (fun n => w.1+((Real.sqrt (ε n)*w.2/L : ℝ) : UnitAddCircle))
        atTop (𝓝 (w.1+0)) := (tendsto_const_nhds (x := w.1)).add (hz.comp hzero)
    simpa only [add_zero] using hw

end ScalarPeriodicKernel
end
end LSV
