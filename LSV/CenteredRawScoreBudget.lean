import LSV.CenteredRawFisherCoercivity

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Restoring the scalar marginal score costs only its squared moment.
There is no need to pass the marginal score strongly to the limit: the
raw derivative is controlled by the larger perspective weight p E[1/w]/w.
Using moments of this auxiliary weight is restricted to the G0 branch. -/
theorem centered_raw_score_divided_bound [IsProbabilityMeasure μ]
    (w f : Ω→ℝ) (S : ℝ)
    (hwpos : ∀ᵐ y ∂μ,0<w y)
    (hw : Integrable w μ) (hiw : Integrable (fun y=>(w y)⁻¹) μ)
    (hf : Integrable f μ) (hwf : Integrable (fun y=>w y*f y) μ)
    (hwone : (∫ y,w y ∂μ)=1) (hfzero : (∫ y,f y ∂μ)=0)
    (hD : Integrable (fun y=>w y*(f y-∫ z,w z*f z ∂μ)^2) μ) :
    Integrable (fun y=>w y*(f y+S)^2/(∫ z,(w z)⁻¹ ∂μ)) μ ∧
    (∫ y,w y*(f y+S)^2/(∫ z,(w z)⁻¹ ∂μ) ∂μ)≤
      2*(∫ y,w y*(f y-∫ z,w z*f z ∂μ)^2 ∂μ)+2*S^2 := by
  let I:=∫ z,(w z)⁻¹ ∂μ
  have hI1 : 1≤I:=calibrated_inverse_weight_mean_ge_one w hwpos hw hiw hwone
  have hI : 0<I:=lt_of_lt_of_le zero_lt_one hI1
  obtain ⟨hfi,hfb⟩:=centered_raw_fisher_divided_bound w f hwpos hw hiw hf hwf hwone hfzero hD
  have hraw:=(centered_raw_fisher_bound w f hwpos hw hiw hf hwf hwone hfzero hD).1
  have hi : Integrable (fun y=>w y*(f y+S)^2) μ := by
    have he : (fun y=>w y*(f y+S)^2)=
        (fun y=>w y*(f y)^2+2*S*(w y*f y)+S^2*w y):=by ext y;ring
    rw [he]
    exact (hraw.add (hwf.const_mul (2*S))).add (hw.const_mul (S^2))
  refine ⟨hi.div_const I,?_⟩
  have hupper : Integrable (fun y=>2*(w y*(f y)^2/I)+2*S^2*(w y/I)) μ:=
    (hfi.const_mul 2).add ((hw.div_const I).const_mul (2*S^2))
  have hineq := integral_mono_ae (hi.div_const I) hupper (by
    filter_upwards [hwpos] with y hy
    have hsq : (f y+S)^2≤2*(f y)^2+2*S^2:=by nlinarith [sq_nonneg (f y-S)]
    have hh:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hy.le) hI.le
    convert hh using 1 <;> ring)
  have hwi : (∫ y,w y/I ∂μ)=1/I:=by rw [integral_div,hwone]
  rw [integral_add (hfi.const_mul 2) ((hw.div_const I).const_mul (2*S^2)),
    integral_const_mul,integral_const_mul,hwi] at hineq
  have hfrac : 1/I≤1:=(div_le_one hI).mpr hI1
  nlinarith [mul_le_mul_of_nonneg_left hfrac (show 0≤2*S^2 by positivity)]

/-- Version using the raw score and its actual unweighted mean. -/
theorem raw_score_perspective_bound [IsProbabilityMeasure μ]
    (w σ : Ω→ℝ)
    (hwpos : ∀ᵐ y ∂μ,0<w y)
    (hw : Integrable w μ) (hiw : Integrable (fun y=>(w y)⁻¹) μ)
    (hσ : Integrable σ μ) (hwσ : Integrable (fun y=>w y*σ y) μ)
    (hwone : (∫ y,w y ∂μ)=1)
    (hD : Integrable (fun y=>w y*(σ y-∫ z,w z*σ z ∂μ)^2) μ) :
    Integrable (fun y=>w y*(σ y)^2/(∫ z,(w z)⁻¹ ∂μ)) μ ∧
    (∫ y,w y*(σ y)^2/(∫ z,(w z)⁻¹ ∂μ) ∂μ)≤
      2*(∫ y,w y*(σ y-∫ z,w z*σ z ∂μ)^2 ∂μ)+2*(∫ z,σ z ∂μ)^2 := by
  let S:=∫ z,σ z ∂μ
  let f:=fun y=>σ y-S
  have hf : Integrable f μ:=hσ.sub (integrable_const S)
  have hwf : Integrable (fun y=>w y*f y) μ:=by
    convert hwσ.sub (hw.mul_const S) using 1
    ext y;simp only [Pi.sub_apply];dsimp [f];ring
  have hfzero : (∫ y,f y ∂μ)=0:=by
    dsimp [f];rw [integral_sub hσ (integrable_const S)]
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul,S,sub_self]
  have hmf : (∫ z,w z*f z ∂μ)=(∫ z,w z*σ z ∂μ)-S:=by
    calc
      _=∫ z,w z*σ z-w z*S ∂μ:=by congr 1;ext z;dsimp [f];ring
      _=_:=by rw [integral_sub hwσ (hw.mul_const S),integral_mul_const,hwone,one_mul]
  have hcenter : (fun y=>w y*(f y-∫ z,w z*f z ∂μ)^2)=
      (fun y=>w y*(σ y-∫ z,w z*σ z ∂μ)^2):=by
    ext y;rw [hmf];dsimp [f];ring
  have hh:=centered_raw_score_divided_bound w f S hwpos hw hiw hf hwf hwone hfzero
    (hcenter ▸ hD)
  have hraw : (fun y=>w y*(f y+S)^2/(∫ z,(w z)⁻¹ ∂μ))=
      (fun y=>w y*(σ y)^2/(∫ z,(w z)⁻¹ ∂μ)):=by ext y;dsimp [f];ring
  rw [hraw,hcenter] at hh
  exact hh

end
end LSV
