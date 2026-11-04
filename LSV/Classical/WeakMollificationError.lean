import LSV.Classical.WeakGlobalTranslations

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution
set_option autoImplicit false
namespace LSV
noncomputable section
local instance : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- A quantitative approximation estimate for a weak W1,1 function. The
mollifier is the concrete normalized positive kernel, not an abstract
approximation family supplied with the desired error. -/
theorem weak_mollification_L1_error
    (p Dx Dy : ℝ×ℝ→ℝ) (hp : Integrable p volume)
    (hDx : Integrable Dx volume) (hDy : Integrable Dy volume)
    (hx : ∀ φ : smoothCompactTests,(∫ z,Dx z*φ z ∂volume)=
      -(∫ z,p z*smoothTestDerivative (1,0) φ z ∂volume))
    (hy : ∀ φ : smoothCompactTests,(∫ z,Dy z*φ z ∂volume)=
      -(∫ z,p z*smoothTestDerivative (0,1) φ z ∂volume)) (n : ℕ) :
    (∫ z,|lsvMollify n p z-p z| ∂volume)≤
      (2/((n:ℝ)+1))*((∫ z,|Dx z| ∂volume)+(∫ z,|Dy z| ∂volume)) := by
  let K:=lsvKernel n
  let r:ℝ:=1/((n:ℝ)+1)
  let G:ℝ:=(∫ z,|Dx z| ∂volume)+(∫ z,|Dy z| ∂volume)
  have hK : Integrable K volume:=lsvKernel_integrable n
  have hK0 (z : ℝ×ℝ) : 0≤K z:=lsvKernel_nonneg n z
  have hKm : (∫ z,K z ∂volume)=1:=lsvKernel_mass n
  have hconv : Integrable (fun w : (ℝ×ℝ)×(ℝ×ℝ)=>K w.2*p (w.1-w.2)) (volume.prod volume) := by
    simpa only [ContinuousLinearMap.lsmul_apply,smul_eq_mul] using
      hK.convolution_integrand (lsmul ℝ ℝ) hp
  have hconst : Integrable (fun w : (ℝ×ℝ)×(ℝ×ℝ)=>K w.2*p w.1) (volume.prod volume) := by
    simpa only [mul_comm] using hp.mul_prod hK
  have hi : Integrable (fun w : (ℝ×ℝ)×(ℝ×ℝ)=>K w.2*|p (w.1-w.2)-p w.1|)
      (volume.prod volume) := by
    apply (hconv.sub hconst).abs.congr
    exact ae_of_all _ (fun w=>by
      change |K w.2*p (w.1-w.2)-K w.2*p w.1|=K w.2*|p (w.1-w.2)-p w.1|
      rw [←mul_sub,abs_mul,abs_of_nonneg (hK0 _)])
  have hmean (z : ℝ×ℝ) : lsvMollify n p z-p z=∫ y,K y*(p (z-y)-p z) ∂volume := by
    have hc : Integrable (fun y=>K y*p (z-y)) volume:=
      (lsvKernel_compact n).convolutionExists_left (lsmul ℝ ℝ)
        (lsvKernel_smooth n).continuous hp.locallyIntegrable z
    simp_rw [mul_sub]
    rw [integral_sub hc (hK.mul_const (p z)),integral_mul_const,hKm,one_mul]
    rfl
  have hpoint (z : ℝ×ℝ) : |lsvMollify n p z-p z|≤∫ y,K y*|p (z-y)-p z| ∂volume := by
    rw [hmean]
    have hh:=norm_integral_le_integral_norm (fun y=>K y*(p (z-y)-p z)) (μ:=volume)
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hK0 _)] using hh
  have hleft:=((lsvMollify_integrable n p hp).sub hp).abs
  have hb:=integral_mono hleft hi.integral_prod_left hpoint
  rw [integral_integral_swap hi] at hb
  have hG : 0≤G:=add_nonneg (integral_nonneg (fun _=>abs_nonneg _))
    (integral_nonneg (fun _=>abs_nonneg _))
  have hr : 0<r:=by dsimp [r]; positivity
  have hbound (y : ℝ×ℝ) : (∫ z,K y*|p (z-y)-p z| ∂volume)≤K y*(2*r*G) := by
    rw [integral_const_mul]
    by_cases hk : K y=0
    · simp [hk]
    have hnorm : ‖y‖<r := by
      have hm : y∈Function.support ((lsvMollifierBump n).normed volume):=hk
      rw [(lsvMollifierBump n).support_normed_eq] at hm
      simpa only [Metric.mem_ball,dist_zero_right,lsvMollifierBump,r] using hm
    have hy1 : |y.1|≤r:=by
      have hh : |y.1|≤‖y‖:=by simpa only [Real.norm_eq_abs] using (norm_fst_le y)
      exact hh.trans hnorm.le
    have hy2 : |y.2|≤r:=by
      have hh : |y.2|≤‖y‖:=by simpa only [Real.norm_eq_abs] using (norm_snd_le y)
      exact hh.trans hnorm.le
    have ht:=weak_global_L1_translation_two_coordinates p Dx Dy hp hDx hDy hx hy (-y)
    simp only [Prod.fst_neg,Prod.snd_neg,abs_neg,←sub_eq_add_neg] at ht
    have hDx0 : 0≤∫ z,|Dx z| ∂volume:=integral_nonneg (fun _=>abs_nonneg _)
    have hDy0 : 0≤∫ z,|Dy z| ∂volume:=integral_nonneg (fun _=>abs_nonneg _)
    have hh : (∫ z,|p (z-y)-p z| ∂volume)≤2*r*G := by
      have h1:=mul_le_mul_of_nonneg_right hy1 hDx0
      have h2:=mul_le_mul_of_nonneg_right hy2 hDy0
      dsimp [G]
      nlinarith [mul_nonneg hr.le hDx0,mul_nonneg hr.le hDy0]
    exact mul_le_mul_of_nonneg_left hh (hK0 y)
  have hb2:=integral_mono hi.integral_prod_right (hK.mul_const (2*r*G)) hbound
  rw [integral_mul_const,hKm,one_mul] at hb2
  have he : 2*r*G=(2/((n:ℝ)+1))*((∫ z,|Dx z| ∂volume)+(∫ z,|Dy z| ∂volume)):=by
    dsimp [r,G]; ring
  exact (hb.trans hb2).trans_eq he

end
end LSV
