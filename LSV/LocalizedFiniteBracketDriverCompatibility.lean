import LSV.LocalizedVariableBracketDriverCompatibility
import LSV.LocalizedFiniteBracketIsometry

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The bounded clips of a progressive integrand have actual continuous
integrals converging to any given finite-energy integral. Their existence
and convergence both follow from the construction and isometry. -/
theorem IsFiniteBracketEnergyItoIntegral.exists_continuous_clip_approximation
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {θ : ℝ→Ω→ℝ}
    {U J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ
      (d.progressiveRealExtension hT.le U) J)
    (hW : Martingale W ℱ μ)
    (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (hWc : ∀ω,Continuous (W · ω))
    (hU : IsStronglyProgressive ℱ U) :
    ∃Bn:ℕ→Ω→C(Icc (0:ℝ) d.T,ℝ),
      (∀n,Measurable (Bn n)) ∧
      (∀n,Martingale (fun t ω=>Bn n ω t) (relativeCompletedFiltration μ ℱ) μ) ∧
      (∀n:ℕ,d.IsUniformGridBracketDensityItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W θ
        (fun s ω=>clip (n+1:ℝ) (d.progressiveRealExtension hT.le U s ω)) (fun t ω=>Bn n ω t)) ∧
      Tendsto (fun n=>∫ω,(Bn n ω ⟨d.T,hT.le,le_rfl⟩-J ⟨d.T,hT.le,le_rfl⟩ ω)^2 ∂μ) atTop (𝓝 0) := by
  have hex (n:ℕ) : ∃Bn:Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable Bn ∧
      Martingale (fun t ω=>Bn ω t) (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsUniformGridBracketDensityItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W θ
        (fun s ω=>clip (n+1:ℝ) (d.progressiveRealExtension hT.le U s ω)) (fun t ω=>Bn ω t) := by
    have hp:IsStronglyProgressive ℱ (fun t ω=>clip (n+1:ℝ) (U t ω)):=
      fun t=>(continuous_clip (n+1:ℝ)).comp_stronglyMeasurable (hU t)
    obtain ⟨Bn,hBm,hBM,hBI,-⟩:=d.exists_continuous_progressive_variableBracket_integral
      hT μ ℱ W hW θ hθm hθi hθn hQ hW2 hWc _ hp (n+1:ℝ) (by positivity)
      (fun _ _=>clip_abs_le _ _ (by positivity))
    exact ⟨Bn,hBm,hBM,hBI⟩
  choose Bn hBm hBM hBI using hex
  refine ⟨Bn,hBm,hBM,hBI,?_⟩
  have he (n:ℕ) := ((hBI n).toFinite (hBM n).stronglyAdapted hθi).terminal_difference_isometry
    (hT:=hT) (hJ.mono_filtration (le_relativeCompletedFiltration μ ℱ))
    (martingale_relativeCompleted μ ℱ W hW) hθm hθi hθn
    (martingale_relativeCompleted μ ℱ _ hQ) hW2
  simpa only [he] using clip_square_error_tendsto (d.bracketEnergyMeasure μ θ)
    (fun w:Ω×ℝ=>d.progressiveRealExtension hT.le U w.2 w.1) hJ.integrand_memLp

/-- Locality with respect to the driver for unbounded progressive
finite-energy integrals. Compatibility follows from real bounded clips,
canonical stochastic sums and optional sampling. -/
theorem finiteBracketIntegrals_eq_before_stop
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W V : Icc (0:ℝ) d.T→Ω→ℝ) (θ η : ℝ→Ω→ℝ)
    (hW : Martingale W ℱ μ) (hV : Martingale V ℱ μ)
    (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hηm : Measurable (fun w:ℝ×Ω=>η w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hηi : Integrable (fun w:Ω×ℝ=>η w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hηn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤η w.2 w.1)
    (hQW : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hQV : Martingale (fun t ω=>(V t ω)^2-d.bracketDensityPrimitive η t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (hV2 : ∀t,MemLp (V t) 2 μ)
    (hWc : ∀ω,Continuous (W · ω)) (hVc : ∀ω,Continuous (V · ω))
    (U J K : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (hJ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ
      (d.progressiveRealExtension hT.le U) J)
    (hK : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ V η
      (d.progressiveRealExtension hT.le U) K)
    (hJM : Martingale J ℱ μ) (hKM : Martingale K ℱ μ)
    (hJc : ∀ω,Continuous (J · ω)) (hKc : ∀ω,Continuous (K · ω))
    (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))))
    (he : ∀ᵐω∂μ,∀t,t≤τ ω→W t ω=V t ω) :
    ∀ᵐω∂μ,∀t,t≤τ ω→J t ω=K t ω := by
  obtain ⟨Jn,-,hJM',hJI',hJL⟩:=hJ.exists_continuous_clip_approximation
    (hT:=hT) hW hθm hθi hθn hQW hW2 hWc hU
  obtain ⟨Kn,-,hKM',hKI',hKL⟩:=hK.exists_continuous_clip_approximation
    (hT:=hT) hV hηm hηi hηn hQV hV2 hVc hU
  let 𝒢:=relativeCompletedFiltration μ ℱ
  have hUG:IsStronglyProgressive 𝒢 U:=fun t=>
    (hU t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hτG:IsStoppingTime 𝒢 (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))):=
    fun t=>le_relativeCompletedFiltration μ ℱ t _ (hτ t)
  have hc (n:ℕ) : ∀ᵐω∂μ,∀t,t≤τ ω→Jn n ω t=Kn n ω t := by
    exact d.boundedBracketIntegrals_eq_before_stop hT μ 𝒢 W V θ η
      (martingale_relativeCompleted μ ℱ W hW) (martingale_relativeCompleted μ ℱ V hV)
      hθm hηm hθi hηi hθn hηn
      (martingale_relativeCompleted μ ℱ _ hQW) (martingale_relativeCompleted μ ℱ _ hQV)
      hW2 hV2 hWc hVc (fun t ω=>clip (n+1:ℝ) (U t ω))
      (fun t ω=>Jn n ω t) (fun t ω=>Kn n ω t)
      (fun t=>(continuous_clip (n+1:ℝ)).comp_stronglyMeasurable (hUG t))
      (n+1:ℝ) (by positivity) (fun _ _=>clip_abs_le _ _ (by positivity))
      (hJI' n) (hKI' n) (hJM' n) (hKM' n)
      (fun ω=>(Jn n ω).continuous) (fun ω=>(Kn n ω).continuous) τ hτG he
  exact d.continuous_martingale_limits_eq_before_stop hT μ 𝒢
    (fun n t ω=>Jn n ω t) (fun n t ω=>Kn n ω t) J K hJM' hKM'
    (martingale_relativeCompleted μ ℱ J hJM) (martingale_relativeCompleted μ ℱ K hKM)
    (fun n ω=>(Jn n ω).continuous) (fun n ω=>(Kn n ω).continuous) hJc hKc
    (fun n=>(hJI' n).integral_memLp _) (fun n=>(hKI' n).integral_memLp _)
    (hJ.integral_memLp _) (hK.integral_memLp _) hJL hKL τ hτG (ae_all_iff.mpr hc)

end OriginalLSVCoefficientValues
end
end LSV
