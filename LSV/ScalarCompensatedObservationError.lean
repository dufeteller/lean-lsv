import LSV.ScalarMomentErrorBounds

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- L1 stability of a compensated coordinate and its compensated square.
The only moment of Y is its second moment; no absolute position occurs. -/
theorem compensated_square_observation_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y A B : Ω → ℝ)
    (hX : Measurable X) (hY : MemLp Y 2 μ) (hYm : Measurable Y)
    (hA : Measurable A) (hB : Integrable B μ) (hBm : Measurable B)
    (E V : ℝ) (hE : 0≤E)
    (hME : (∫⁻ z,ENNReal.ofReal ((X z-Y z)^4) ∂μ)≤ENNReal.ofReal E)
    (hAE : (∫⁻ z,ENNReal.ofReal ((A z-B z)^4) ∂μ)≤ENNReal.ofReal E)
    (hV : (∫ z,(Y z)^2 ∂μ)≤V) :
    Integrable X μ ∧ Integrable (fun z=>(X z)^2-A z) μ ∧
    (∫ z,|X z-Y z| ∂μ)≤Real.sqrt (Real.sqrt E) ∧
    (∫ z,|((X z)^2-A z)-((Y z)^2-B z)| ∂μ)≤
      2*Real.sqrt (Real.sqrt E)*Real.sqrt V+Real.sqrt E+Real.sqrt (Real.sqrt E) := by
  have hMerr := fourth_error_lower_moments μ _ (hX.sub hYm) E hE hME
  have hAerr := fourth_error_lower_moments μ _ (hA.sub hBm) E hE hAE
  have hX2 : MemLp X 2 μ := by
    have he := hMerr.1.add hY
    simpa only [Pi.add_apply,sub_add_cancel] using he
  have hAi : Integrable A μ := by
    have he := (hAerr.1.integrable (by norm_num)).add hB
    simpa only [Pi.add_apply,sub_add_cancel] using he
  refine ⟨hX2.integrable (by norm_num),hX2.integrable_sq.sub hAi,hMerr.2.2,?_⟩
  have hsq : Integrable (fun z=>(X z)^2-(Y z)^2) μ := hX2.integrable_sq.sub hY.integrable_sq
  have hAb : Integrable (fun z=>A z-B z) μ := hAi.sub hB
  have he : (fun z=>|((X z)^2-A z)-((Y z)^2-B z)|)=
      (fun z=>|((X z)^2-(Y z)^2)-(A z-B z)|) := by funext z; congr 1; ring
  rw [he]
  have htri := integral_mono_ae ((hsq.sub hAb).abs) (hsq.abs.add hAb.abs)
    (ae_of_all _ (fun z=>abs_sub _ _))
  simp only [Pi.add_apply,Pi.sub_apply] at htri hMerr hAerr
  rw [integral_add hsq.abs hAb.abs] at htri
  have hqs := integral_abs_square_error μ X Y hX2 hY (Real.sqrt E) V hMerr.2.1 hV
  linarith [hAerr.2.2]

end
end LSV
