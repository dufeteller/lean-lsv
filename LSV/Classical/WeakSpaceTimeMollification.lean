import LSV.Classical.WeakMollificationError

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution
set_option autoImplicit false
namespace LSV
noncomputable section
local instance : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- Spatial mollification leaves the time coordinate unchanged. -/
def spatialMollification (n : ℕ) (p : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  lsvMollify n (fun z=>p (w.1,z)) w.2

theorem spatialMollification_measurable (n : ℕ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (hp : Measurable p) : Measurable (spatialMollification n p) := by
  have hm : Measurable (fun w : (ℝ×(ℝ×ℝ))×(ℝ×ℝ)=>
      p (w.1.1,w.2)*lsvKernel n (w.1.2-w.2)) :=
    (hp.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((lsvKernel_smooth n).continuous.measurable.comp
        (measurable_fst.snd.sub measurable_snd))
  have hh:=hm.stronglyMeasurable.integral_prod_right' (ν:=volume)
  change Measurable (fun w : ℝ×(ℝ×ℝ)=>lsvMollify n (fun z=>p (w.1,z)) w.2)
  simp_rw [lsvMollify_eq_right,convolution_def]
  exact hh.measurable

/-- Convolution with the actual normalized nonnegative kernel contracts L1. -/
theorem lsvMollify_L1_le (n : ℕ) (p : ℝ×ℝ→ℝ) (hp : Integrable p volume) :
    (∫ z,|lsvMollify n p z| ∂volume)≤∫ z,|p z| ∂volume := by
  have hpoint (z : ℝ×ℝ) : |lsvMollify n p z|≤lsvMollify n (fun y=>|p y|) z := by
    simp_rw [lsvMollify_eq_right,convolution_def]
    have hh:=norm_integral_le_integral_norm
      (fun y=>p y*lsvKernel n (z-y)) (μ:=volume)
    simpa only [ContinuousLinearMap.lsmul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (lsvKernel_nonneg n _)] using hh
  have hb:=integral_mono (lsvMollify_integrable n p hp).abs
    (lsvMollify_integrable n (fun z=>|p z|) hp.abs) hpoint
  rw [lsvMollify_mass n (fun z=>|p z|) hp.abs] at hb
  exact hb

theorem spatialMollification_integrable (μ : Measure ℝ) [SFinite μ]
    (n : ℕ) (p : ℝ×(ℝ×ℝ)→ℝ) (hpm : Measurable p)
    (hp : Integrable p (μ.prod volume)) :
    Integrable (spatialMollification n p) (μ.prod volume) := by
  apply (integrable_prod_iff (spatialMollification_measurable n p hpm).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hp.prod_right_ae] with t ht
    exact lsvMollify_integrable n (fun z=>p (t,z)) ht
  · apply hp.integral_norm_prod_left.mono'
      ((spatialMollification_measurable n p hpm).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    filter_upwards [hp.prod_right_ae] with t ht
    have hb:=lsvMollify_L1_le n (fun z=>p (t,z)) ht
    change |∫ z,|lsvMollify n (fun z=>p (t,z)) z| ∂volume|≤∫ z,|p (t,z)| ∂volume
    rw [abs_of_nonneg (integral_nonneg (fun z=>abs_nonneg _))]
    exact hb

/-- The quantitative spatial error integrates in time under L1 space-time
weak-derivative budgets. Slice identities are required only almost everywhere. -/
theorem weak_spatialMollification_L1_error (μ : Measure ℝ) [SFinite μ]
    (p Dx Dy : ℝ×(ℝ×ℝ)→ℝ) (hpm : Measurable p)
    (hp : Integrable p (μ.prod volume))
    (hDx : Integrable Dx (μ.prod volume)) (hDy : Integrable Dy (μ.prod volume))
    (hweak : ∀ᵐ t ∂μ,
      (∀ φ : smoothCompactTests,(∫ z,Dx (t,z)*φ z ∂volume)=
        -(∫ z,p (t,z)*smoothTestDerivative (1,0) φ z ∂volume)) ∧
      (∀ φ : smoothCompactTests,(∫ z,Dy (t,z)*φ z ∂volume)=
        -(∫ z,p (t,z)*smoothTestDerivative (0,1) φ z ∂volume))) (n : ℕ) :
    (∫ w,|spatialMollification n p w-p w| ∂μ.prod volume)≤
      (2/((n:ℝ)+1))*((∫ w,|Dx w| ∂μ.prod volume)+(∫ w,|Dy w| ∂μ.prod volume)) := by
  have hi : Integrable (fun w=>|spatialMollification n p w-p w|) (μ.prod volume):=
    ((spatialMollification_integrable μ n p hpm hp).sub hp).abs
  have hb:=integral_mono_ae hi.integral_prod_left
    ((hDx.abs.integral_prod_left.add hDy.abs.integral_prod_left).const_mul (2/((n:ℝ)+1))) (by
      filter_upwards [hp.prod_right_ae,hDx.prod_right_ae,hDy.prod_right_ae,hweak]
        with t hpt hxt hyt hwt
      exact weak_mollification_L1_error (fun z=>p (t,z)) (fun z=>Dx (t,z))
        (fun z=>Dy (t,z)) hpt hxt hyt hwt.1 hwt.2 n)
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul,integral_add hDx.abs.integral_prod_left hDy.abs.integral_prod_left] at hb
  rw [integral_prod _ hi,integral_prod _ hDx.abs,integral_prod _ hDy.abs]
  exact hb

end
end LSV
