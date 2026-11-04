import LSV.BorelCompletedCalibration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV.Calibration
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The completed conditional moment has the correct weighted marginal,
also on zero-mass fibres. This is the identity needed for conditional
expectation, distinct from the calibrated-flux identity. -/
theorem completedConditionalMoment_weighted_marginal
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀z,0≤p z) (hV : ∀z,0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν)) :
    ∀ᵐx∂μ,completedConditionalMoment (ν:=ν) p V x*(∫y,p (x,y) ∂ν)=
      ∫y,V (x,y)*p (x,y) ∂ν := by
  have hid:=(completedConditionalMoment_ae_identification p V hpm hVm hp
    (ae_of_all _ hp0) (ae_of_all _ (fun z _=>hV z)) hVp).1
  filter_upwards [hid,hp.prod_right_ae] with x hx hpx
  by_cases hq:(∫y,p (x,y) ∂ν)=0
  · have hpz:∀ᵐy∂ν,p (x,y)=0:=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun y=>hp0 (x,y))) hpx).mp hq
    rw [hq,mul_zero]
    symm
    apply integral_eq_zero_of_ae
    exact hpz.mono (fun _ h=>by simp [h])
  · rw [hx hq]
    exact div_mul_cancel₀ _ hq

theorem completedConditionalMoment_weighted_integrable
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀z,0≤p z) (hV : ∀z,0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν)) :
    Integrable (fun z=>completedConditionalMoment (ν:=ν) p V z.1*p z) (μ.prod ν) := by
  let M:=completedConditionalMoment (ν:=ν) p V
  have hMm:=completedConditionalMoment_measurable (ν:=ν) p V hpm hVm
  apply (integrable_prod_iff ((hMm.comp measurable_fst).mul hpm).aestronglyMeasurable).mpr
  refine ⟨hp.prod_right_ae.mono (fun x hx=>hx.const_mul (M x)),?_⟩
  apply hVp.integral_prod_left.congr
  filter_upwards [completedConditionalMoment_weighted_marginal p V hpm hVm hp hp0 hV hVp] with x hx
  have hn : (fun y=>‖M x*p (x,y)‖)=(fun y=>M x*p (x,y)) := by
    funext y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (completedConditionalMoment_positive p V x).le (hp0 (x,y)))]
  change (∫y,V (x,y)*p (x,y) ∂ν)=(∫y,‖M x*p (x,y)‖ ∂ν)
  rw [hn,integral_const_mul]
  exact hx.symm

/-- The density-weighted function and its candidate conditional moment
are genuinely integrable under the joint law, without an inverse moment
of the conditional denominator. -/
theorem completedConditionalMoment_law_integrability
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀z,0≤p z) (hV : ∀z,0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν)) :
    let κ:=(μ.prod ν).withDensity (fun z=>ENNReal.ofReal (p z))
    Integrable V κ ∧
      Integrable (fun z=>completedConditionalMoment (ν:=ν) p V z.1) κ := by
  constructor
  · apply (integrable_withDensity_iff_integrable_smul₀'
      hpm.aemeasurable.ennreal_ofReal
      (ae_of_all (μ.prod ν) (fun _=>ENNReal.ofReal_lt_top)) (g:=V)).mpr
    simpa only [ENNReal.toReal_ofReal (hp0 _),smul_eq_mul,mul_comm] using hVp
  · apply (integrable_withDensity_iff_integrable_smul₀'
      hpm.aemeasurable.ennreal_ofReal
      (ae_of_all (μ.prod ν) (fun _=>ENNReal.ofReal_lt_top))
      (g:=fun z=>completedConditionalMoment (ν:=ν) p V z.1)).mpr
    simpa only [ENNReal.toReal_ofReal (hp0 _),smul_eq_mul,mul_comm] using
      completedConditionalMoment_weighted_integrable p V hpm hVm hp hp0 hV hVp

/-- Equality on every event determined by the first coordinate. -/
theorem completedConditionalMoment_setIntegral
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀z,0≤p z) (hV : ∀z,0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν))
    (A : Set X) (hA : MeasurableSet A) :
    let κ:=(μ.prod ν).withDensity (fun z=>ENNReal.ofReal (p z))
    (∫z in Prod.fst ⁻¹' A,completedConditionalMoment (ν:=ν) p V z.1 ∂κ)=
      ∫z in Prod.fst ⁻¹' A,V z ∂κ := by
  dsimp only
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hpm.ennreal_ofReal
      (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) _ (hA.preimage measurable_fst),
    setIntegral_withDensity_eq_setIntegral_toReal_smul hpm.ennreal_ofReal
      (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) _ (hA.preimage measurable_fst)]
  simp only [ENNReal.toReal_ofReal (hp0 _),smul_eq_mul]
  have hMi : Integrable (fun z=>p z*completedConditionalMoment (ν:=ν) p V z.1) (μ.prod ν):=by
    simpa only [mul_comm] using completedConditionalMoment_weighted_integrable p V hpm hVm hp hp0 hV hVp
  have hVi : Integrable (fun z=>p z*V z) (μ.prod ν):=by simpa only [mul_comm] using hVp
  have he : Prod.fst ⁻¹' A=A×ˢ(univ : Set Y):=by ext z;simp
  rw [he,setIntegral_prod _ hMi.integrableOn,setIntegral_prod _ hVi.integrableOn]
  simp only [Measure.restrict_univ,integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (completedConditionalMoment_weighted_marginal
    p V hpm hVm hp hp0 hV hVp)] with x hx
  simpa only [mul_comm] using hx

/-- The literal completed quotient is a version of conditional expectation
under the joint density. No positivity of the marginal and no lower bound
or inverse moment of its conditional mean is an input. -/
theorem completedConditionalMoment_condExp
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀z,0≤p z) (hV : ∀z,0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν)) :
    let κ:=(μ.prod ν).withDensity (fun z=>ENNReal.ofReal (p z))
    (fun z=>completedConditionalMoment (ν:=ν) p V z.1)=ᵐ[κ]
      κ[V|MeasurableSpace.comap (Prod.fst : X×Y→X) inferInstance] := by
  let κ:=(μ.prod ν).withDensity (fun z=>ENNReal.ofReal (p z))
  letI : IsFiniteMeasure κ:=isFiniteMeasure_withDensity_ofReal hp.2
  have hi:=completedConditionalMoment_law_integrability p V hpm hVm hp hp0 hV hVp
  have hm := (measurable_fst : Measurable (Prod.fst : X×Y→X)).comap_le
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hi.1
    (fun _ _ _=>hi.2.integrableOn) _ _
  · intro A hA _
    obtain ⟨S,hS,rfl⟩:=MeasurableSpace.measurableSet_comap.mp hA
    exact completedConditionalMoment_setIntegral p V hpm hVm hp hp0 hV hVp S hS
  · exact ((completedConditionalMoment_measurable (ν:=ν) p V hpm hVm).comp
      (comap_measurable (Prod.fst : X×Y→X))).stronglyMeasurable.aestronglyMeasurable

end
end LSV.Calibration
