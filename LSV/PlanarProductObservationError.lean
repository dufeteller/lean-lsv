import LSV.ScalarCompensatedObservationError

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- Stability of a mixed product using only moments of anchored
martingales and their errors. No independence is required. -/
theorem integral_abs_product_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y U V : Ω→ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (E C : ℝ) (hE : 0≤E)
    (heX : (∫z,(X z-Y z)^2 ∂μ)≤E) (heU : (∫z,(U z-V z)^2 ∂μ)≤E)
    (hY2 : (∫z,(Y z)^2 ∂μ)≤C) (hV2 : (∫z,(V z)^2 ∂μ)≤C) :
    (∫z,|X z*U z-Y z*V z| ∂μ)≤2*Real.sqrt E*Real.sqrt C+E := by
  have hdX:=hX.sub hY
  have hdU:=hU.sub hV
  have hi1 : Integrable (fun z=>|X z-Y z| * |V z|) μ:=by
    simpa only [Pi.sub_apply,Pi.mul_apply,abs_mul] using (hdX.integrable_mul hV).abs
  have hi2 : Integrable (fun z=>|U z-V z| * |Y z|) μ:=by
    simpa only [Pi.sub_apply,Pi.mul_apply,abs_mul] using (hdU.integrable_mul hY).abs
  have hi3 : Integrable (fun z=>|X z-Y z| * |U z-V z|) μ:=by
    simpa only [Pi.sub_apply,Pi.mul_apply,abs_mul] using (hdX.integrable_mul hdU).abs
  have he (z : Ω) : |X z*U z-Y z*V z|≤
      |X z-Y z| * |V z|+|U z-V z| * |Y z|+|X z-Y z| * |U z-V z|:=by
    calc |X z*U z-Y z*V z|=|(X z-Y z)*V z+(U z-V z)*Y z+(X z-Y z)*(U z-V z)|:=by congr 1; ring
      _≤|(X z-Y z)*V z+(U z-V z)*Y z|+|(X z-Y z)*(U z-V z)|:=abs_add_le _ _
      _≤(|(X z-Y z)*V z|+|(U z-V z)*Y z|)+|(X z-Y z)*(U z-V z)|:=
        add_le_add (abs_add_le _ _) le_rfl
      _=_:=by simp only [abs_mul]
  have hb:=integral_mono_ae ((hX.integrable_mul hU).sub (hY.integrable_mul hV)).abs
    ((hi1.add hi2).add hi3) (ae_of_all _ he)
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at hb
  have hsum12:=integral_add hi1 hi2
  have hsum123:=integral_add (hi1.add hi2) hi3
  simp only [Pi.add_apply] at hsum12 hsum123
  rw [hsum123,hsum12] at hb
  have h1:=(integral_abs_mul_le_sqrt μ (fun z=>X z-Y z) V hdX hV).trans
    (mul_le_mul (Real.sqrt_le_sqrt heX) (Real.sqrt_le_sqrt hV2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h2:=(integral_abs_mul_le_sqrt μ (fun z=>U z-V z) Y hdU hY).trans
    (mul_le_mul (Real.sqrt_le_sqrt heU) (Real.sqrt_le_sqrt hY2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h3:=(integral_abs_mul_le_sqrt μ (fun z=>X z-Y z) (fun z=>U z-V z) hdX hdU).trans
    (mul_le_mul (Real.sqrt_le_sqrt heX) (Real.sqrt_le_sqrt heU) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.mul_self_sqrt hE] at h3
  change (∫z,|X z*U z-Y z*V z| ∂μ)≤_ at hb
  linarith

/-- Fourth errors yield L1 stability of two compensated coordinates and
their mixed compensated product. All integrability is derived. -/
theorem compensated_product_observation_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y U V A B : Ω→ℝ)
    (hX : Measurable X) (hY : MemLp Y 2 μ) (hYm : Measurable Y)
    (hU : Measurable U) (hV : MemLp V 2 μ) (hVm : Measurable V)
    (hA : Measurable A) (hB : Integrable B μ) (hBm : Measurable B)
    (E C : ℝ) (hE : 0≤E)
    (heX : (∫⁻z,ENNReal.ofReal ((X z-Y z)^4) ∂μ)≤ENNReal.ofReal E)
    (heU : (∫⁻z,ENNReal.ofReal ((U z-V z)^4) ∂μ)≤ENNReal.ofReal E)
    (heA : (∫⁻z,ENNReal.ofReal ((A z-B z)^4) ∂μ)≤ENNReal.ofReal E)
    (hY2 : (∫z,(Y z)^2 ∂μ)≤C) (hV2 : (∫z,(V z)^2 ∂μ)≤C) :
    Integrable X μ ∧ Integrable U μ ∧ Integrable (fun z=>X z*U z-A z) μ ∧
    (∫z,|X z-Y z| ∂μ)≤Real.sqrt (Real.sqrt E) ∧
    (∫z,|U z-V z| ∂μ)≤Real.sqrt (Real.sqrt E) ∧
    (∫z,|(X z*U z-A z)-(Y z*V z-B z)| ∂μ)≤
      2*Real.sqrt (Real.sqrt E)*Real.sqrt C+Real.sqrt E+Real.sqrt (Real.sqrt E) := by
  have hx:=fourth_error_lower_moments μ _ (hX.sub hYm) E hE heX
  have hu:=fourth_error_lower_moments μ _ (hU.sub hVm) E hE heU
  have ha:=fourth_error_lower_moments μ _ (hA.sub hBm) E hE heA
  have hX2 : MemLp X 2 μ:=by simpa only [Pi.add_apply,sub_add_cancel] using hx.1.add hY
  have hU2 : MemLp U 2 μ:=by simpa only [Pi.add_apply,sub_add_cancel] using hu.1.add hV
  have hAi : Integrable A μ:=by
    simpa only [Pi.add_apply,sub_add_cancel] using (ha.1.integrable (by norm_num)).add hB
  refine ⟨hX2.integrable (by norm_num),hU2.integrable (by norm_num),
    (hX2.integrable_mul hU2).sub hAi,hx.2.2,hu.2.2,?_⟩
  have hp : Integrable (fun z=>X z*U z-Y z*V z) μ:=
    (hX2.integrable_mul hU2).sub (hY.integrable_mul hV)
  have hAB : Integrable (fun z=>A z-B z) μ:=hAi.sub hB
  have he : (fun z=>|(X z*U z-A z)-(Y z*V z-B z)|)=
      (fun z=>|(X z*U z-Y z*V z)-(A z-B z)|):=by funext z; congr 1; ring
  rw [he]
  have hb:=integral_mono_ae (hp.sub hAB).abs (hp.abs.add hAB.abs)
    (ae_of_all _ (fun z=>abs_sub _ _))
  simp only [Pi.add_apply,Pi.sub_apply] at hb
  rw [integral_add hp.abs hAB.abs] at hb
  have hprod:=integral_abs_product_error μ X Y U V hX2 hY hU2 hV
    (Real.sqrt E) C (Real.sqrt_nonneg _) hx.2.1 hu.2.1 hY2 hV2
  change (∫z,|(X z*U z-Y z*V z)-(A z-B z)| ∂μ)≤_ at hb
  have ha1:=ha.2.2
  simp only [Pi.sub_apply] at ha1
  linarith

end
end LSV
