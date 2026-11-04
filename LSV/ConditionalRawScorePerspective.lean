import LSV.CenteredRawScoreBudget

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)

/-- Reverse direction for the actual conditional density, with no
strict positivity requirement on the joint density. -/
theorem normalizedDensity_weighted_integrable (p : Y→ℝ) (q : ℝ) (hq : 0<q)
    (hp : Integrable p ν) (hp0 : ∀ᵐ y ∂ν,0≤p y) (f : Y→ℝ)
    (hf : Integrable f (normalizedDensityMeasure ν p q)) :
    Integrable (fun y=>f y*p y) ν := by
  have hρ:=(hp.aestronglyMeasurable.aemeasurable.div_const q).ennreal_ofReal
  have hi:=(integrable_withDensity_iff_integrable_smul₀' hρ
    (ae_of_all ν (fun y=>ENNReal.ofReal_lt_top))).mp hf
  apply (hi.mul_const q).congr
  filter_upwards [hp0] with y hy
  simp only [Pi.mul_apply,smul_eq_mul,ENNReal.toReal_ofReal (div_nonneg hy hq.le)]
  field_simp

/-- Conditional raw-score perspective estimate. The divisor is the
actual inverse-weight mean, and all means are computed from p/q. -/
theorem conditional_raw_score_perspective (p w σ : Y→ℝ) (q S : ℝ)
    (hq : 0<q) (hp : Integrable p ν) (hp0 : ∀ᵐ y ∂ν,0≤p y)
    (hmass : (∫ y,p y ∂ν)=q) (hwpos : ∀ y,0<w y)
    (hwp : Integrable (fun y=>w y*p y) ν)
    (hiwp : Integrable (fun y=>(w y)⁻¹*p y) ν)
    (hσp : Integrable (fun y=>σ y*p y) ν)
    (hwσp : Integrable (fun y=>(w y*σ y)*p y) ν)
    (hwmean : (∫ y,w y*p y ∂ν)=q)
    (hσmean : (∫ y,σ y*p y ∂ν)=q*S)
    (hE : Integrable (fun y=>(w y*(σ y-(∫ z,(w z*σ z)*p z ∂ν)/q)^2)*p y) ν) :
    let H:=(∫ y,(w y)⁻¹*p y ∂ν)/q
    1≤H ∧ Integrable (fun y=>(w y*(σ y)^2/H)*p y) ν ∧
      (∫ y,(w y*(σ y)^2/H)*p y ∂ν)≤
        2*(∫ y,(w y*(σ y-(∫ z,(w z*σ z)*p z ∂ν)/q)^2)*p y ∂ν)+2*q*S^2 := by
  let μ:=normalizedDensityMeasure ν p q
  letI : IsProbabilityMeasure μ:=normalizedDensity_probability ν p q hq hp hp0 hmass
  have hw:=normalizedDensity_integrable_of_weighted ν p q hq hp hp0 w hwp
  have hiw:=normalizedDensity_integrable_of_weighted ν p q hq hp hp0 (fun y=>(w y)⁻¹) hiwp
  have hσ:=normalizedDensity_integrable_of_weighted ν p q hq hp hp0 σ hσp
  have hwσ:=normalizedDensity_integrable_of_weighted ν p q hq hp hp0 (fun y=>w y*σ y) hwσp
  have hwn : (∫ y,w y ∂μ)=1:=by
    rw [normalizedDensity_integral ν p q hq hp hp0,hwmean,div_self hq.ne']
  have hwm : (∫ y,w y*σ y ∂μ)=(∫ y,(w y*σ y)*p y ∂ν)/q:=
    normalizedDensity_integral ν p q hq hp hp0 _
  have hsm : (∫ y,σ y ∂μ)=S:=by
    rw [normalizedDensity_integral ν p q hq hp hp0,hσmean];field_simp
  have he := normalizedDensity_integrable_of_weighted ν p q hq hp hp0
    (fun y=>w y*(σ y-(∫ z,(w z*σ z)*p z ∂ν)/q)^2) hE
  rw [←hwm] at he
  have hH:=(calibrated_inverse_weight_mean_ge_one w (ae_of_all _ hwpos) hw hiw hwn)
  obtain ⟨hri,hrb⟩:=raw_score_perspective_bound w σ (ae_of_all _ hwpos) hw hiw hσ hwσ hwn he
  have hHi : (∫ y,(w y)⁻¹ ∂μ)=(∫ y,(w y)⁻¹*p y ∂ν)/q:=
    normalizedDensity_integral ν p q hq hp hp0 _
  rw [hHi] at hH hri hrb
  refine ⟨hH,normalizedDensity_weighted_integrable ν p q hq hp hp0 _ hri,?_⟩
  rw [normalizedDensity_integral ν p q hq hp hp0,
    normalizedDensity_integral ν p q hq hp hp0,hwm,hsm] at hrb
  have hh:=(div_le_iff₀ hq).mp hrb
  have heq (A : ℝ) : (2*(A/q)+2*S^2)*q=2*A+2*q*S^2:=by
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hq.ne']
    ring
  exact hh.trans_eq (heq _)

end
end LSV
