import LSV.ConditionalCenteredRootEstimate
import LSV.RootTimeBudgets

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace LSV
noncomputable section

/-- The L1 norm of an actual raw derivative is controlled by the Lr norm
of its root derivative, with unit mass. Zero-density points are included. -/
theorem raw_derivative_L1_power_le_root_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p D : Ω→ℝ) (r : ℝ) (hr : 1<r)
    (hp : Integrable p μ) (hp0 : ∀ᵐ z ∂μ,0≤p z) (hmass : (∫ z,p z ∂μ)=1)
    (hD : Integrable D μ) (hz : ∀ᵐ z ∂μ,p z=0→D z=0)
    (hG : Integrable (fun z=>|rootGradient (1/r) (p z) (D z)|^r) μ) :
    (∫ z,|D z| ∂μ)^r≤r^r*(∫ z,|rootGradient (1/r) (p z) (D z)|^r ∂μ) := by
  let σ := fun z=>D z/p z
  have hscore : ∀ᵐ z ∂μ,D z=p z*σ z := hz.mono (fun z hz=>weak_score_identity _ _ hz)
  have habs : ∀ᵐ z ∂μ,|D z|=|σ z| *p z := by
    filter_upwards [hp0,hscore] with z hp hs
    rw [hs,abs_mul,abs_of_nonneg hp]
    ring
  have hscale : r^r*(1/r)^r=1 := by
    rw [← Real.mul_rpow (by linarith : 0≤r) (by positivity),mul_one_div_cancel (by linarith : r≠0),Real.one_rpow]
  have hpower : ∀ᵐ z ∂μ,abs (abs (σ z))^r*p z=r^r*|rootGradient (1/r) (p z) (D z)|^r := by
    filter_upwards [hp0,hscore] with z hp hs
    rw [rootGradient_power_identity r _ _ _ hr hp hs,abs_abs]
    calc
      _ = (r^r*(1/r)^r)*(|σ z|^r*p z) := by rw [hscale,one_mul]
      _ = _ := by ring
  have hi1 : Integrable (fun z=>|σ z| *p z) μ := hD.abs.congr habs
  have hir : Integrable (fun z=>abs (abs (σ z))^r*p z) μ := (hG.const_mul (r^r)).congr (hpower.mono (fun z hz=>hz.symm))
  have hj := conditional_signed_mean_power_bound μ p (fun z=>|σ z|) 1 r (by norm_num)
    hr.le hp hp0 hmass hi1 hir
  have he1 : (∫ z,|σ z| *p z ∂μ)=(∫ z,|D z| ∂μ) := integral_congr_ae (habs.mono (fun z hz=>hz.symm))
  have he2 : (∫ z,abs (abs (σ z))^r*p z ∂μ)=r^r*(∫ z,|rootGradient (1/r) (p z) (D z)|^r ∂μ) := by
    rw [integral_congr_ae hpower,integral_const_mul]
  rw [he1,he2,div_one,one_mul,abs_of_nonneg (integral_nonneg (fun _=>abs_nonneg _))] at hj
  exact hj

/-- Fubini and the preceding unit-mass estimate give the actual mixed
Lr(time;L1(space)) derivative budget, without a finite spatial volume loss. -/
theorem raw_gradient_mixed_time_budget {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [SFinite μ] [SFinite ν]
    (p D : Ω × X→ℝ) (r : ℝ) (hr : 1<r)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ z ∂μ.prod ν,0≤p z)
    (hmass : ∀ᵐ t ∂μ,(∫ z,p (t,z) ∂ν)=1)
    (hD : Integrable D (μ.prod ν)) (hz : ∀ᵐ z ∂μ.prod ν,p z=0→D z=0)
    (hG : Integrable (fun z=>|rootGradient (1/r) (p z) (D z)|^r) (μ.prod ν)) :
    Integrable (fun t=>(∫ z,|D (t,z)| ∂ν)^r) μ ∧
    (∫ t,(∫ z,|D (t,z)| ∂ν)^r ∂μ)≤
      r^r*(∫ t,∫ z,|rootGradient (1/r) (p (t,z)) (D (t,z))|^r ∂ν ∂μ) := by
  have hb : ∀ᵐ t ∂μ,(∫ z,|D (t,z)| ∂ν)^r≤
      r^r*(∫ z,|rootGradient (1/r) (p (t,z)) (D (t,z))|^r ∂ν) := by
    filter_upwards [hp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,hmass,
      hD.prod_right_ae,Measure.ae_ae_of_ae_prod hz,hG.prod_right_ae]
      with t hp hp0 hm hD hz hG
    exact raw_derivative_L1_power_le_root_integral ν _ _ r hr hp hp0 hm hD hz hG
  have hi : Integrable (fun t=>(∫ z,|D (t,z)| ∂ν)^r) μ := by
    apply (hG.integral_prod_left.const_mul (r^r)).mono'
      (hD.abs.integral_prod_left.aemeasurable.pow_const r).aestronglyMeasurable
    filter_upwards [hb] with t ht
    rwa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (integral_nonneg (fun _=>abs_nonneg _)) _)]
  refine ⟨hi,?_⟩
  have hh:=integral_mono_ae hi (hG.integral_prod_left.const_mul (r^r)) hb
  simpa only [integral_const_mul] using hh

end
end LSV
