import LSV.IntegratedConditionalJensen

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV.Calibration
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- A finite positive measurable completion of the literal conditional
moment. No positive lower bound is introduced on the density's support. -/
def completedConditionalMoment (p V : X×Y→ℝ) (x : X) : ℝ :=
  let M:=conditionalMoment (ν := ν) p V (fun x=>∫ y,p (x,y) ∂ν) x
  if 0<M then M else 1

theorem completedConditionalMoment_positive (p V : X×Y→ℝ) (x : X) :
    0<completedConditionalMoment (ν := ν) p V x := by
  dsimp only [completedConditionalMoment]
  split_ifs with h
  · exact h
  · exact zero_lt_one

theorem completedConditionalMoment_measurable (p V : X×Y→ℝ)
    (hp : Measurable p) (hV : Measurable V) :
    Measurable (completedConditionalMoment (ν := ν) p V) := by
  have hq : Measurable (fun x=>∫ y,p (x,y) ∂ν):=
    hp.stronglyMeasurable.integral_prod_right'.measurable
  have hm := conditionalMoment_measurable (ν := ν) p V _ hp hV hq
  exact hm.ite (measurableSet_lt measurable_const hm) measurable_const

/-- The completion agrees with the true quotient on all relevant fibres,
and multiplying by the joint density removes the exceptional fibres. The
zero-marginal case is proved using the actual fibre integral, not discarded
by assuming the price marginal is strictly positive. -/
theorem completedConditionalMoment_ae_identification
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν))
    (hp0 : ∀ᵐ z ∂μ.prod ν,0≤p z)
    (hV : ∀ᵐ z ∂μ.prod ν,p z≠0→0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν)) :
    (∀ᵐ x ∂μ,(∫ y,p (x,y) ∂ν)≠0→
      completedConditionalMoment (ν := ν) p V x=
        conditionalMoment (ν := ν) p V (fun x=>∫ y,p (x,y) ∂ν) x) ∧
    ((fun z=>V z*p z/completedConditionalMoment (ν := ν) p V z.1)=ᵐ[μ.prod ν]
      flux (ν := ν) p V (fun x=>∫ y,p (x,y) ∂ν)) := by
  have hf : ∀ᵐ x ∂μ,
      ((∫ y,p (x,y) ∂ν)≠0→
        completedConditionalMoment (ν := ν) p V x=
          conditionalMoment (ν := ν) p V (fun x=>∫ y,p (x,y) ∂ν) x) ∧
      ((∫ y,p (x,y) ∂ν)=0→∀ᵐ y ∂ν,p (x,y)=0) := by
    filter_upwards [hp.prod_right_ae,hVp.prod_right_ae,
      Measure.ae_ae_of_ae_prod hp0,Measure.ae_ae_of_ae_prod hV] with x hpi hVi h0 hpos
    constructor
    · intro hq
      have hqp : 0<∫ y,p (x,y) ∂ν :=
        lt_of_le_of_ne (integral_nonneg_of_ae h0) (Ne.symm hq)
      have hA := weighted_integral_positive (fun y=>p (x,y)) (fun y=>V (x,y)) h0 hpos hVi hqp
      have hM : 0<conditionalMoment (ν := ν) p V (fun x=>∫ y,p (x,y) ∂ν) x:=div_pos hA hqp
      exact ite_eq_left hM
    · intro hq
      exact (integral_eq_zero_iff_of_nonneg_ae h0 hpi).mp hq
  refine ⟨hf.mono (fun x hx=>hx.1),?_⟩
  have hqm : Measurable (fun x=>∫ y,p (x,y) ∂ν) :=
    hpm.stronglyMeasurable.integral_prod_right'.measurable
  have hMm := conditionalMoment_measurable (ν := ν) p V _ hpm hVm hqm
  have hraw := (hVm.mul hpm).div (hMm.comp measurable_fst)
  have hcmp := (hVm.mul hpm).div
    ((completedConditionalMoment_measurable (ν := ν) p V hpm hVm).comp measurable_fst)
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [hf] with x hx
    by_cases hq:(∫ y,p (x,y) ∂ν)=0
    · filter_upwards [hx.2 hq] with y hy
      simp [hy,flux]
    · exact ae_of_all _ (fun y=>by rw [hx.1 hq]; rfl)
  · exact measurableSet_eq_fun hcmp hraw

/-- Completing the denominator preserves the exact calibrated fibre
mass and global mass. All integrability is derived from the two linear
densities p and Vp, without an inverse-moment assumption on M. -/
theorem completedConditionalMoment_calibration
    (p V : X×Y→ℝ) (hpm : Measurable p) (hVm : Measurable V)
    (hp : Integrable p (μ.prod ν))
    (hp0 : ∀ᵐ z ∂μ.prod ν,0≤p z)
    (hV : ∀ᵐ z ∂μ.prod ν,p z≠0→0<V z)
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν)) :
    Integrable (fun z=>V z*p z/completedConditionalMoment (ν := ν) p V z.1) (μ.prod ν) ∧
    (∀ᵐ x ∂μ,(∫ y,V (x,y)*p (x,y)/completedConditionalMoment (ν := ν) p V x ∂ν)=
      ∫ y,p (x,y) ∂ν) ∧
    (∀ᵐ z ∂μ.prod ν,0≤V z*p z/completedConditionalMoment (ν := ν) p V z.1) ∧
    (∫ z,V z*p z/completedConditionalMoment (ν := ν) p V z.1 ∂μ.prod ν)=
      ∫ z,p z ∂μ.prod ν := by
  have he := (completedConditionalMoment_ae_identification p V hpm hVm hp hp0 hV hVp).2
  have hr := integrable_flux_nonnegative_marginal p V (fun x=>∫ y,p (x,y) ∂ν)
    hp hp0 hV hVp (Filter.EventuallyEq.rfl)
  refine ⟨hr.1.congr he.symm,?_,?_,?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod he,hr.2.1] with x hx hmass
    exact (integral_congr_ae hx).trans hmass
  · filter_upwards [he,hr.2.2.1] with z hz hn
    rwa [hz]
  · exact (integral_congr_ae he).trans hr.2.2.2

end
end LSV.Calibration
