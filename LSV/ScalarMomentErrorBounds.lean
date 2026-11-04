import LSV.ScalarPathCompensated

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem integral_abs_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ z,|X z| * |Y z| ∂μ)≤Real.sqrt (∫ z,(X z)^2 ∂μ)*Real.sqrt (∫ z,(Y z)^2 ∂μ) := by
  have he := integral_mul_norm_le_Lp_mul_Lq (μ:=μ) (p:=2) (q:=2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩)
    (by simpa using hX) (by simpa using hY)
  simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow] using he

/-- A fourth-moment error controls both the second moment and the L1 error.
All integrability is derived, not added as a premise. -/
theorem fourth_error_lower_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (C : ℝ) (hC : 0≤C) (hb : (∫⁻ z,ENNReal.ofReal ((X z)^4) ∂μ)≤ENNReal.ofReal C) :
    MemLp X 2 μ ∧ (∫ z,(X z)^2 ∂μ)≤Real.sqrt C ∧
      (∫ z,|X z| ∂μ)≤Real.sqrt (Real.sqrt C) := by
  have h4 : Integrable (fun z=>(X z)^4) μ := by
    refine ⟨(hX.pow_const 4).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    have ha (z : Ω) : |(X z)^4|=(X z)^4 := abs_of_nonneg (by positivity)
    simp_rw [ha]
    exact lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  have h4bound : (∫ z,(X z)^4 ∂μ)≤C := by
    have he := ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ (fun z=>by positivity))
    rw [← he] at hb
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hb
  have hXsq : MemLp (fun z=>(X z)^2) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hX.pow_const 2).aestronglyMeasurable).mpr
    simpa only [← pow_mul] using h4
  have hi2 : Integrable (fun z=>(X z)^2) μ := hXsq.integrable (by norm_num)
  have hX2 : MemLp X 2 μ := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hi2
  have hb2 := integral_abs_mul_le_sqrt μ (fun z=>(X z)^2) (fun _=>1) hXsq (memLp_const 1)
  simp only [abs_pow,sq_abs,abs_one,mul_one,one_pow,integral_const,probReal_univ,
    one_smul,Real.sqrt_one,← pow_mul] at hb2
  have h2 : (∫ z,(X z)^2 ∂μ)≤Real.sqrt C := hb2.trans (Real.sqrt_le_sqrt h4bound)
  refine ⟨hX2,h2,?_⟩
  have hb1 := integral_abs_mul_le_sqrt μ X (fun _=>1) hX2 (memLp_const 1)
  simp only [abs_one,mul_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at hb1
  exact hb1.trans (Real.sqrt_le_sqrt h2)

theorem integrable_bounded_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F X : Ω → ℝ) (hF : Measurable F) (hX : Integrable X μ)
    (B : ℝ) (hb : ∀ z,|F z|≤B) : Integrable (fun z=>F z*X z) μ := by
  apply Integrable.mono' (hX.norm.const_mul B) (hF.aestronglyMeasurable.mul hX.aestronglyMeasurable)
  exact ae_of_all _ (fun z=>by
    change |F z*X z|≤B*|X z|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _))

theorem integral_bounded_mul_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F X : Ω → ℝ) (hF : Measurable F) (hX : Integrable X μ)
    (B : ℝ) (hb : ∀ z,|F z|≤B) :
    |∫ z,F z*X z ∂μ|≤B*(∫ z,|X z| ∂μ) := by
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have he := integral_mono_ae (integrable_bounded_mul μ F X hF hX B hb |>.norm)
    (hX.abs.const_mul B) (ae_of_all _ (fun z=>by
      simp only [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)))
  simpa only [integral_const_mul] using he

/-- Stability of the square uses only a second moment of the discrete
martingale and a second-moment error. -/
theorem integral_abs_square_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (E C : ℝ) (hE : (∫ z,(X z-Y z)^2 ∂μ)≤E) (hC : (∫ z,(Y z)^2 ∂μ)≤C) :
    (∫ z,|(X z)^2-(Y z)^2| ∂μ)≤2*Real.sqrt E*Real.sqrt C+E := by
  have hd : MemLp (fun z=>X z-Y z) 2 μ := hX.sub hY
  have hm : Integrable (fun z=>|X z-Y z| * |Y z|) μ := by
    simpa only [Pi.mul_apply,abs_mul] using (hd.integrable_mul hY).abs
  have hb (z : Ω) : |(X z)^2-(Y z)^2|≤2*(|X z-Y z| * |Y z|)+(X z-Y z)^2 := by
    calc |(X z)^2-(Y z)^2|=|2*((X z-Y z)*Y z)+(X z-Y z)^2| := by congr 1; ring
      _ ≤|2*((X z-Y z)*Y z)|+|(X z-Y z)^2| := abs_add_le _ _
      _ = _ := by norm_num [abs_mul,abs_of_nonneg (sq_nonneg (X z-Y z))]
  have hi : Integrable (fun z=>2*(|X z-Y z| * |Y z|)+(X z-Y z)^2) μ :=
    (hm.const_mul 2).add hd.integrable_sq
  have he := integral_mono_ae (hX.integrable_sq.sub hY.integrable_sq |>.abs) hi (ae_of_all _ hb)
  rw [integral_add (hm.const_mul 2) hd.integrable_sq,integral_const_mul] at he
  have hh := integral_abs_mul_le_sqrt μ (fun z=>X z-Y z) Y hd hY
  have hh' := hh.trans (mul_le_mul (Real.sqrt_le_sqrt hE) (Real.sqrt_le_sqrt hC)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change (∫ z,|(X z)^2-(Y z)^2| ∂μ)≤_ at he
  nlinarith

theorem integral_bounded_observation_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F Xs Xt Ys Yt : Ω → ℝ) (hF : Measurable F)
    (hXs : Integrable Xs μ) (hXt : Integrable Xt μ)
    (hYs : Integrable Ys μ) (hYt : Integrable Yt μ)
    (B E : ℝ) (hB : 0≤B) (hb : ∀ z,|F z|≤B)
    (hs : (∫ z,|Xs z-Ys z| ∂μ)≤E) (ht : (∫ z,|Xt z-Yt z| ∂μ)≤E)
    (hz : (∫ z,F z*(Yt z-Ys z) ∂μ)=0) :
    |∫ z,F z*(Xt z-Xs z) ∂μ|≤2*B*E := by
  have hi : Integrable (fun z=>F z*(Yt z-Ys z)) μ := integrable_bounded_mul μ F _ hF (hYt.sub hYs) B hb
  have hit : Integrable (fun z=>F z*(Xt z-Yt z)) μ := integrable_bounded_mul μ F _ hF (hXt.sub hYt) B hb
  have his : Integrable (fun z=>F z*(Xs z-Ys z)) μ := integrable_bounded_mul μ F _ hF (hXs.sub hYs) B hb
  have he : (fun z=>F z*(Xt z-Xs z))=(fun z=>F z*(Yt z-Ys z)+
      (F z*(Xt z-Yt z)-F z*(Xs z-Ys z))) := by funext z; ring
  have hid : Integrable (fun z=>F z*(Xt z-Yt z)-F z*(Xs z-Ys z)) μ := hit.sub his
  rw [he,integral_add hi hid,hz,zero_add,integral_sub hit his]
  have hh := abs_sub_le (∫ z,F z*(Xt z-Yt z) ∂μ) 0 (∫ z,F z*(Xs z-Ys z) ∂μ)
  simp only [sub_zero,zero_sub,abs_neg] at hh
  have h1 := integral_bounded_mul_abs_le μ F _ hF (hXt.sub hYt) B hb
  have h2 := integral_bounded_mul_abs_le μ F _ hF (hXs.sub hYs) B hb
  simp only [Pi.sub_apply] at h1 h2
  have h1' := mul_le_mul_of_nonneg_left ht hB
  have h2' := mul_le_mul_of_nonneg_left hs hB
  linarith

end
end LSV
