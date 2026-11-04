import LSV.LocalizedItoRepresentatives

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem IsFiniteEnergyItoIntegral.mono_filtration
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ 𝒢 : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F : ℝ→Ω→ℝ} {J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT μ ℱ W F J) (hle : ∀t,ℱ t≤𝒢 t) :
    d.IsFiniteEnergyItoIntegral hT μ 𝒢 W F J := by
  obtain ⟨Fn,Jn,hJn,hJa,hE,hL⟩:=hJ.approximation
  exact ⟨hJ.integrand_measurable,hJ.integrand_memLp,hJ.integral_memLp,
    Fn,Jn,fun n=>(hJn n).mono_filtration hle,fun n t=>(hJa n t).mono (hle t),hE,hL⟩

theorem IsFiniteEnergyItoIntegral.congr_integral
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F : ℝ→Ω→ℝ} {J K : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT μ ℱ W F J) (he : ∀t,J t=ᵐ[μ]K t) :
    d.IsFiniteEnergyItoIntegral hT μ ℱ W F K := by
  obtain ⟨Fn,Jn,hJn,hJa,hE,hL⟩:=hJ.approximation
  refine ⟨hJ.integrand_measurable,hJ.integrand_memLp,fun t=>(hJ.integral_memLp t).ae_eq (he t),
    Fn,Jn,hJn,hJa,hE,?_⟩
  intro t
  have hi (n : ℕ) : (∫ω,(Jn n t ω-K t ω)^2 ∂μ)=∫ω,(Jn n t ω-J t ω)^2 ∂μ :=
    integral_congr_ae ((he t).mono (fun ω hω=>by dsimp; rw [hω]))
  simpa only [hi] using hL t

/-- Continuous stochastic integrals for every progressive finite-energy
integrand are constructed from the original continuous driver and its two
martingale identities. No approximating integral or limit is assumed. -/
theorem exists_continuous_finiteEnergyItoIntegral_of_progressive
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (hWc : ∀ω,Continuous (W · ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (hE : MemLp (fun w : Ω×ℝ=>d.progressiveRealExtension hT.le U w.2 w.1)
      2 (μ.prod (volume.restrict (Ioc 0 d.T)))) :
    ∃B : Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable B ∧
      Martingale (fun t ω=>B ω t) (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsFiniteEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
        (d.progressiveRealExtension hT.le U) (fun t ω=>B ω t) := by
  have he (n : ℕ) : ∃Bn : Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable Bn ∧
      Martingale (fun t ω=>Bn ω t) (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsUniformGridItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
        (fun s ω=>clip (n+1:ℝ) (d.progressiveRealExtension hT.le U s ω)) (fun t ω=>Bn ω t) := by
    have hp : IsStronglyProgressive ℱ (fun t ω=>clip (n+1:ℝ) (U t ω)) :=
      fun t=>(continuous_clip (n+1:ℝ)).comp_stronglyMeasurable (hU t)
    obtain ⟨Jn,hJM,hJI⟩:=d.exists_uniformGridItoIntegral_of_progressive hT μ ℱ W hW hQ hW2 _ hp
      (n+1:ℝ) (by positivity) (fun _ _=>clip_abs_le _ _ (by positivity))
    exact hJI.exists_continuous_path_version (hT:=hT) hW hW2 hWc
  choose Bn hBm hBM hBI using he
  obtain ⟨J,hJM,hJc,hJI⟩:=d.exists_continuous_finiteEnergyItoIntegral hT μ _ W
    (martingale_relativeCompleted μ ℱ W hW) (martingale_relativeCompleted μ ℱ _ hQ) hW2
    (fun n s ω=>clip (n+1:ℝ) (d.progressiveRealExtension hT.le U s ω))
    (fun n t ω=>Bn n ω t) hBI (fun n=>(hBM n).stronglyAdapted) (fun n ω=>(Bn n ω).continuous)
    (d.progressiveRealExtension hT.le U) (d.progressiveRealExtension_measurable hT.le ℱ U hU) hE
    (clip_square_error_tendsto _ _ hE)
  obtain ⟨B,hBm,hBe⟩:=exists_measurable_continuous_path_version μ d.T J
    (fun t=>((hJM.stronglyAdapted t).mono ((relativeCompletedFiltration μ ℱ).le t)).measurable) hJc
  have hBa : StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) := by
    rw [← relativeCompletedFiltration_idempotent μ ℱ]
    apply stronglyAdapted_relativeCompleted_of_ae μ _ _ (fun t=>(ContinuousMap.measurable_eval t).comp hBm)
    intro t
    exact (hJM.stronglyAdapted t).aestronglyMeasurable.congr (hBe.mono (fun ω hω=>(hω t).symm))
  have heq (t) : J t=ᵐ[μ](fun ω=>B ω t):=hBe.mono (fun ω hω=>(hω t).symm)
  exact ⟨B,hBm,hJM.congr hBa heq,hJI.congr_integral heq⟩

end OriginalLSVCoefficientValues
end
end LSV
