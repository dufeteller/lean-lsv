import LSV.LocalizedVariableBracketEnergyIdentification

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV
noncomputable section

/-- Actual weighted energies have continuous increasing paths almost surely,
with no boundedness assumption on either factor. -/
theorem weighted_energy_primitive_continuous_monotone
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (T : ℝ) (hT : 0≤T) (F θ : ℝ→Ω→ℝ)
    (hi : Integrable (fun w:Ω×ℝ=>(F w.2 w.1)^2*θ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 T))))
    (hn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 T)),0≤θ w.2 w.1) :
    ∀ᵐω∂μ,Continuous (fun t:Icc (0:ℝ) T=>∫s in Ioc 0 t.1,(F s ω)^2*θ s ω) ∧
      Monotone (fun t:Icc (0:ℝ) T=>∫s in Ioc 0 t.1,(F s ω)^2*θ s ω) := by
  filter_upwards [hi.prod_right_ae,Measure.ae_ae_of_ae_prod hn] with ω hω hnω
  have hii : IntervalIntegrable (fun s=>(F s ω)^2*θ s ω) volume 0 T:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hω
  have hc : ContinuousOn (fun t=>∫s in 0..t,(F s ω)^2*θ s ω) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hii (a:=0) left_mem_uIcc
  constructor
  · have hcr:=hc.comp_continuous continuous_subtype_val (fun t=>t.2)
    convert hcr using 1
    funext t
    exact (intervalIntegral.integral_of_le t.2.1).symm
  · intro s t hst
    apply setIntegral_mono_set
      (hω.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.2.2) le_rfl))
    · exact (hnω.filter_mono (ae_mono (Measure.restrict_mono
        (Ioc_subset_Ioc le_rfl t.2.2) le_rfl))).mono
        (fun u hu=>mul_nonneg (sq_nonneg _) hu)
    · exact ae_of_all _ (fun r hr=>⟨hr.1,hr.2.trans hst⟩)

namespace OriginalLSVCoefficientValues

/-- The unbounded progressive finite-energy integral, together with its
actual quadratic compensator, is constructed on the same probability space.
This treats variable absolutely continuous brackets, not yet arbitrary local
drivers or the superposition theorem for a Fokker--Planck equation. -/
theorem progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (θ : ℝ→Ω→ℝ) (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (hWc : ∀ᵐω∂μ,Continuous (W · ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (hE : MemLp (fun w:Ω×ℝ=>d.progressiveRealExtension hT.le U w.2 w.1)
      2 (d.bracketEnergyMeasure μ θ)) :
    ∃B:Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable B ∧
      Martingale (fun t ω=>B ω t) (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsFiniteBracketEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W θ
        (d.progressiveRealExtension hT.le U) (fun t ω=>B ω t) ∧
      Martingale (fun t ω=>(B ω t)^2-
        (∫s in Ioc 0 t.1,(d.progressiveRealExtension hT.le U s ω)^2*θ s ω))
        (relativeCompletedFiltration μ ℱ) μ ∧
      (∀ᵐω∂μ,Continuous (fun t:Icc (0:ℝ) d.T=>∫s in Ioc 0 t.1,
        (d.progressiveRealExtension hT.le U s ω)^2*θ s ω) ∧
        Monotone (fun t:Icc (0:ℝ) d.T=>∫s in Ioc 0 t.1,
        (d.progressiveRealExtension hT.le U s ω)^2*θ s ω)) := by
  let F:=d.progressiveRealExtension hT.le U
  let 𝒢:=relativeCompletedFiltration μ ℱ
  have hFm:Measurable (fun w:ℝ×Ω=>F w.1 w.2):=d.progressiveRealExtension_measurable hT.le ℱ U hU
  have hex (n:ℕ) : ∃Bn:Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable Bn ∧
      Martingale (fun t ω=>Bn ω t) 𝒢 μ ∧
      d.IsUniformGridBracketDensityItoIntegral hT.le μ 𝒢 W θ
        (fun s ω=>clip (n+1:ℝ) (F s ω)) (fun t ω=>Bn ω t) ∧
      Martingale (fun t ω=>(Bn ω t)^2-
        (∫s in Ioc 0 t.1,(clip (n+1:ℝ) (F s ω))^2*θ s ω)) 𝒢 μ := by
    have hp : IsStronglyProgressive ℱ (fun t ω=>clip (n+1:ℝ) (U t ω)):=
      fun t=>(continuous_clip (n+1:ℝ)).comp_stronglyMeasurable (hU t)
    exact d.exists_variableBracket_integral_ae_continuous_driver hT μ ℱ W hW
      θ hθm hθi hθn hQ hW2 hWc _ hp (n+1:ℝ) (by positivity)
      (fun _ _=>clip_abs_le _ _ (by positivity))
  choose Bn hBm hBM hBI hBQ using hex
  obtain ⟨J,hJM,hJc,hJI,hJL⟩:=d.exists_continuous_finiteBracketEnergyItoIntegral hT μ
    𝒢 W (martingale_relativeCompleted μ ℱ W hW)
    θ hθm hθi hθn (martingale_relativeCompleted μ ℱ _ hQ) hW2
    (fun n s ω=>clip (n+1:ℝ) (F s ω)) (fun n t ω=>Bn n ω t)
    hBI hBM (fun n ω=>(Bn n ω).continuous) F hFm hE (clip_square_error_tendsto _ _ hE)
  have hraw:=d.bracketEnergy_memLp_integrable_square μ θ F hθm hθn hE
  have hprefix (t:Icc (0:ℝ) d.T):Integrable (fun w:Ω×ℝ=>(F w.2 w.1)^2*θ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 t.1))):=
    hraw.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono
      (Ioc_subset_Ioc le_rfl t.2.2) le_rfl))
  obtain ⟨A,hAa,hAi,hAe,hAQ⟩:=exists_square_compensator_of_L2_L1_limit μ 𝒢
    (fun n t ω=>Bn n ω t)
    (fun n t ω=>∫s in Ioc 0 t.1,(clip (n+1:ℝ) (F s ω))^2*θ s ω)
    (fun n=>(hBI n).integral_memLp)
    (fun n t=>martingale_compensator_integrable μ 𝒢 (fun t ω=>Bn n ω t) _
      (hBI n).integral_memLp (hBQ n) t) hBQ J
    (fun t ω=>∫s in Ioc 0 t.1,(F s ω)^2*θ s ω) hJM.stronglyAdapted hJI.integral_memLp
    (fun t=>(hprefix t).integral_prod_left) hJL
    (fun t=>clip_weighted_primitive_square_L1 μ (volume.restrict (Ioc 0 t.1)) F θ hFm hθm (hprefix t))
  obtain ⟨B,hBm',hBe⟩:=exists_measurable_continuous_path_version μ d.T J
    (fun t=>((hJM.stronglyAdapted t).mono (𝒢.le t)).measurable) hJc
  have hBa : StronglyAdapted (relativeCompletedFiltration μ 𝒢) (fun t ω=>B ω t) := by
    apply stronglyAdapted_relativeCompleted_of_ae μ 𝒢 _ (fun t=>(ContinuousMap.measurable_eval t).comp hBm')
    exact fun t=>(hJM.stronglyAdapted t).aestronglyMeasurable.congr (hBe.mono (fun ω hω=>(hω t).symm))
  have hAa' : StronglyAdapted (relativeCompletedFiltration μ 𝒢)
      (fun t ω=>∫s in Ioc 0 t.1,(F s ω)^2*θ s ω) := by
    apply stronglyAdapted_relativeCompleted_of_ae μ 𝒢 _
    · intro t
      exact ((hFm.pow_const 2).mul hθm).stronglyMeasurable.integral_prod_left'.measurable
    · exact fun t=>(hAa t).aestronglyMeasurable.congr (hAe t)
  have hQg : Martingale (fun t ω=>(B ω t)^2-(∫s in Ioc 0 t.1,(F s ω)^2*θ s ω))
      (relativeCompletedFiltration μ 𝒢) μ := by
    apply (martingale_relativeCompleted μ 𝒢 _ hAQ).congr (fun t=>(hBa t).pow 2 |>.sub (hAa' t))
    intro t
    filter_upwards [hBe,hAe t] with ω hω hAω
    rw [←hω t,hAω]
    rfl
  have hcomp:relativeCompletedFiltration μ 𝒢=𝒢:=relativeCompletedFiltration_idempotent μ ℱ
  rw [hcomp] at hBa hQg
  have he (t) : J t=ᵐ[μ](fun ω=>B ω t):=hBe.mono (fun ω hω=>(hω t).symm)
  exact ⟨B,hBm',hJM.congr hBa he,hJI.congr_integral he,hQg,
    weighted_energy_primitive_continuous_monotone μ d.T hT.le F θ hraw hθn⟩

end OriginalLSVCoefficientValues
end
end LSV
