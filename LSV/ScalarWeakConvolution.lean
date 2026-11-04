import LSV.ScalarH1Flux
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarTensorTest (L : ℝ) (β χ : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hχ : ContDiff ℝ ∞ χ) (hp : Function.Periodic χ L) : scalarPeriodicTests L :=
  ⟨fun tx => β tx.1*χ tx.2,(hβ.comp contDiff_fst).mul (hχ.comp contDiff_snd),
    fun t x => by dsimp only; rw [hp]⟩

theorem scalarTensorTest_derivative (L : ℝ) (β χ : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hχ : ContDiff ℝ ∞ χ) (hp : Function.Periodic χ L) (tx : ℝ × ℝ) :
    scalarPeriodicDerivative L (scalarTensorTest L β χ hβ hχ hp) tx=β tx.1*deriv χ tx.2 := by
  have h := smooth_slice_derivative_y _ (scalarTensorTest L β χ hβ hχ hp).property.1 tx.1 tx.2
  have he := (hχ.differentiable (by simp) tx.2).hasDerivAt.const_mul (β tx.1)
  exact h.unique he

namespace ScalarPeriodicKernel
variable {L : ℝ}

/-- Convolution of an arbitrary integrable signed function; no pointwise
regularity or positivity is required of the input. -/
def densityConvolution (K : ScalarPeriodicKernel L) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Icc 0 L, q y*K.value (x-y)

theorem densityConvolution_continuous (K : ScalarPeriodicKernel L) (hL : 0<L)
    (q : ℝ → ℝ) (hq : Integrable q (volume.restrict (Icc 0 L))) :
    Continuous (K.densityConvolution q) := by
  obtain ⟨C,hC,hb⟩ := K.bounded hL
  apply continuous_of_dominated (bound := fun y => |q y| * C)
  · intro x
    exact hq.aestronglyMeasurable.mul
      (K.smooth.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro x
    refine ae_of_all _ (fun y => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  · exact hq.abs.mul_const C
  · exact ae_of_all _ (fun y => continuous_const.mul
      (K.smooth.continuous.comp (continuous_id.sub continuous_const)))

end ScalarPeriodicKernel

/-- Spatial differentiation commutes with convolution for a weak derivative.
The equality is first justified at each x by smooth temporal tests. -/
theorem scalar_weak_convolution_at (T L : ℝ) (q Q : ℝ × ℝ → ℝ)
    (h : HasScalarPeriodicWeakDerivative T L q Q) (K : ScalarPeriodicKernel L) (x : ℝ) :
    (fun t => K.densityConvolution (fun y => Q (t,y)) x) =ᵐ[activeTimeMeasure T]
      (fun t => K.derivative.densityConvolution (fun y => q (t,y)) x) := by
  have hq (J : ScalarPeriodicKernel L) := scalar_periodic_product_integrable T L q
    (fun tx => J.value (x-tx.2)) h.1
    (J.smooth.continuous.comp (continuous_const.sub continuous_snd))
  have hQ := scalar_periodic_product_integrable T L Q
    (fun tx => K.value (x-tx.2)) h.2.1
    (K.smooth.continuous.comp (continuous_const.sub continuous_snd))
  apply ae_eq_of_integral_contDiff_smul_eq hQ.integral_prod_left.locallyIntegrable
    (hq K.derivative).integral_prod_left.locallyIntegrable
  intro β hβ _
  let φ := scalarTensorTest L β (K.reflected x) hβ (K.reflected_smooth x) (K.reflected_periodic x)
  have hw := h.2.2 φ
  have hd (tx : ℝ × ℝ) : scalarPeriodicDerivative L φ tx=-(β tx.1*K.derivative.value (x-tx.2)) := by
    rw [scalarTensorTest_derivative,K.reflected_deriv]
    ring
  simp_rw [hd,mul_neg,integral_neg,neg_neg] at hw
  have hiq := scalar_periodic_product_integrable T L q
    (fun tx => β tx.1*K.derivative.value (x-tx.2)) h.1
    ((hβ.continuous.comp continuous_fst).mul
      (K.derivative.smooth.continuous.comp (continuous_const.sub continuous_snd)))
  have hiQ := scalar_periodic_product_integrable T L Q
    (fun tx => β tx.1*K.value (x-tx.2)) h.2.1
    ((hβ.continuous.comp continuous_fst).mul
      (K.smooth.continuous.comp (continuous_const.sub continuous_snd)))
  have hc (f : ℝ × ℝ → ℝ) (J : ScalarPeriodicKernel L)
      (hi : Integrable (fun tx => f tx*(β tx.1*J.value (x-tx.2))) (activePriceMeasure T L)) :
      (∫ t, β t • J.densityConvolution (fun y => f (t,y)) x ∂activeTimeMeasure T)=
        ∫ tx, f tx*(β tx.1*J.value (x-tx.2)) ∂activePriceMeasure T L := by
    unfold activePriceMeasure at hi ⊢
    rw [integral_prod _ hi]
    apply integral_congr_ae
    refine ae_of_all _ (fun t => ?_)
    simp only [ScalarPeriodicKernel.densityConvolution,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => by ring)
  change (∫ t, β t • K.densityConvolution (fun y => Q (t,y)) x ∂activeTimeMeasure T)=
    ∫ t, β t • K.derivative.densityConvolution (fun y => q (t,y)) x ∂activeTimeMeasure T
  rw [hc Q K hiQ,hc q K.derivative hiq]
  exact hw

/-- A countable dense family and continuity of convolution give a common
full-measure set of times, with equality for ALL spatial evaluation points.
No uncountable intersection of exceptional sets is taken. -/
theorem scalar_weak_convolution (T L : ℝ) (hL : 0<L) (q Q : ℝ × ℝ → ℝ)
    (h : HasScalarPeriodicWeakDerivative T L q Q) (K : ScalarPeriodicKernel L) :
    ∀ᵐ t ∂activeTimeMeasure T, ∀ x : ℝ,
      K.densityConvolution (fun y => Q (t,y)) x=
        K.derivative.densityConvolution (fun y => q (t,y)) x := by
  have hr : ∀ᵐ t ∂activeTimeMeasure T, ∀ r : ℚ,
      K.densityConvolution (fun y => Q (t,y)) (r:ℝ)=
        K.derivative.densityConvolution (fun y => q (t,y)) (r:ℝ) :=
    ae_all_iff.mpr (fun r => scalar_weak_convolution_at T L q Q h K (r:ℝ))
  filter_upwards [hr,h.1.prod_right_ae,h.2.1.prod_right_ae] with t ht hqt hQt
  have he := Continuous.ext_on Rat.denseRange_cast
    (K.densityConvolution_continuous hL _ hQt)
    (K.derivative.densityConvolution_continuous hL _ hqt)
    (by rintro _ ⟨r,rfl⟩; exact ht r)
  intro x
  exact congrFun he x

end
end LSV
