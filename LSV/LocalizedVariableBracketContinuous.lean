import LSV.LocalizedVariableBracketCompensator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem IsUniformGridBracketDensityItoIntegral.congr_driver
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W V : Icc (0:ℝ) d.T→Ω→ℝ} {θ F : ℝ→Ω→ℝ} {J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsUniformGridBracketDensityItoIntegral hT μ ℱ W θ F J)
    (he : ∀ᵐω∂μ,∀t,W t ω=V t ω) :
    d.IsUniformGridBracketDensityItoIntegral hT μ ℱ V θ F J := by
  obtain ⟨H,C,hC,hHa,hHb,hE,hL⟩:=hJ.approximation
  refine ⟨hJ.integrand_measurable,hJ.integrand_bounded,hJ.integral_memLp,H,C,hC,hHa,hHb,hE,?_⟩
  intro t
  have hid (n:ℕ) : (∫ω,(elementaryMartingaleProcess V (d.scalarNormalizationGrid hT n) (H n) (n+1) t ω-J t ω)^2 ∂μ)=
      ∫ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n) (H n) (n+1) t ω-J t ω)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with ω hω
    simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,hω]
  simpa only [hid] using hL t

/-- A genuine continuous-path version of the bounded progressive integral,
with the same actual weighted quadratic compensator. -/
theorem exists_continuous_progressive_variableBracket_integral
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (θ : ℝ→Ω→ℝ) (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (hWc : ∀ω,Continuous (W · ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (C : ℝ) (hC : 0≤C) (hb : ∀s ω,|U s ω|≤C) :
    ∃B : Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable B ∧
      Martingale (fun t ω=>B ω t) (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsUniformGridBracketDensityItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W θ
        (d.progressiveRealExtension hT.le U) (fun t ω=>B ω t) ∧
      Martingale (fun t ω=>(B ω t)^2-
        (∫s in Ioc 0 t.1,(d.progressiveRealExtension hT.le U s ω)^2*θ s ω))
        (relativeCompletedFiltration μ ℱ) μ := by
  obtain ⟨J,hJM,hJI,hAa,hJQ⟩:=d.exists_progressive_variableBracket_integral_with_compensator
    hT μ ℱ W hW θ hθm hθi hθn hQ hW2 U hU C hC hb
  obtain ⟨K,hKM,hKc,hKI,hJK⟩:=hJI.exists_continuous_version_and_eq (hT:=hT) hW hW2 hWc
  obtain ⟨B,hBm,hBe⟩:=exists_measurable_continuous_path_version μ d.T K
    (fun t=>((hKM.stronglyAdapted t).mono (ℱ.le t)).measurable) hKc
  have hBa : StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) := by
    apply stronglyAdapted_relativeCompleted_of_ae μ ℱ _ (fun t=>(ContinuousMap.measurable_eval t).comp hBm)
    intro t
    exact (hKM.stronglyAdapted t).aestronglyMeasurable.congr (hBe.mono (fun ω hω=>(hω t).symm))
  have he (t) : K t=ᵐ[μ](fun ω=>B ω t):=hBe.mono (fun ω hω=>(hω t).symm)
  refine ⟨B,hBm,(martingale_relativeCompleted μ ℱ K hKM).congr hBa he,
    (hKI.mono_filtration (le_relativeCompletedFiltration μ ℱ)).congr_integral he,?_⟩
  apply hJQ.congr (fun t=>(hBa t).pow 2 |>.sub (hAa t))
  intro t
  exact ((hJK t).trans (he t)).mono (fun ω hω=>by dsimp; rw [hω])

/-- The preceding construction needs only almost surely continuous paths of
the original martingale. Relative augmentation and a path-valued version are
constructed explicitly; no usual-conditions hypothesis is imposed on ℱ. -/
theorem exists_variableBracket_integral_ae_continuous_driver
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
    (C : ℝ) (hC : 0≤C) (hb : ∀s ω,|U s ω|≤C) :
    ∃B : Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable B ∧
      Martingale (fun t ω=>B ω t) (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsUniformGridBracketDensityItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W θ
        (d.progressiveRealExtension hT.le U) (fun t ω=>B ω t) ∧
      Martingale (fun t ω=>(B ω t)^2-
        (∫s in Ioc 0 t.1,(d.progressiveRealExtension hT.le U s ω)^2*θ s ω))
        (relativeCompletedFiltration μ ℱ) μ := by
  obtain ⟨V,hVm,hVe⟩:=exists_measurable_continuous_path_version μ d.T W
    (fun t=>((hW.stronglyAdapted t).mono (ℱ.le t)).measurable) hWc
  have he (t) : W t=ᵐ[μ](fun ω=>V ω t):=hVe.mono (fun ω hω=>(hω t).symm)
  have hVa : StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>V ω t) := by
    apply stronglyAdapted_relativeCompleted_of_ae μ ℱ _ (fun t=>(ContinuousMap.measurable_eval t).comp hVm)
    exact fun t=>(hW.stronglyAdapted t).aestronglyMeasurable.congr (he t)
  have hAa : StronglyAdapted ℱ (d.bracketDensityPrimitive θ) := by
    intro t
    convert (hW.stronglyMeasurable t).pow 2 |>.sub (hQ.stronglyMeasurable t) using 1
    funext ω; dsimp only [Pi.sub_apply,Pi.pow_apply]; ring
  have hVM:=(martingale_relativeCompleted μ ℱ W hW).congr hVa he
  have hVQ : Martingale (fun t ω=>(V ω t)^2-d.bracketDensityPrimitive θ t ω)
      (relativeCompletedFiltration μ ℱ) μ := by
    apply (martingale_relativeCompleted μ ℱ _ hQ).congr
      (fun t=>(hVa t).pow 2 |>.sub ((hAa t).mono (le_relativeCompletedFiltration μ ℱ t)))
    intro t
    exact (he t).mono (fun ω hω=>by dsimp; rw [hω])
  have hV2 (t) : MemLp (fun ω=>V ω t) 2 μ:=(hW2 t).ae_eq (he t)
  have hUc : IsStronglyProgressive (relativeCompletedFiltration μ ℱ) U := by
    intro t
    exact (hU t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  obtain ⟨B,hBm,hBM,hBI,hBQ⟩:=d.exists_continuous_progressive_variableBracket_integral hT μ
    (relativeCompletedFiltration μ ℱ) (fun t ω=>V ω t) hVM θ hθm hθi hθn hVQ hV2
    (fun ω=>(V ω).continuous) U hUc C hC hb
  simp only [relativeCompletedFiltration_idempotent] at hBM hBI hBQ
  exact ⟨B,hBm,hBM,hBI.congr_driver hVe,hBQ⟩

end OriginalLSVCoefficientValues
end
end LSV
