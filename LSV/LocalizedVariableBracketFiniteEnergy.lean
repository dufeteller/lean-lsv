import LSV.LocalizedVariableBracketIsometry

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Completion of genuine bounded stochastic integrals in the actual random
bracket-energy measure. The integrand need not be bounded. -/
structure IsFiniteBracketEnergyItoIntegral (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (θ F : ℝ→Ω→ℝ)
    (J : Icc (0:ℝ) d.T→Ω→ℝ) : Prop where
  integrand_measurable : Measurable (fun w:ℝ×Ω=>F w.1 w.2)
  integrand_memLp : MemLp (fun w:Ω×ℝ=>F w.2 w.1) 2 (d.bracketEnergyMeasure μ θ)
  integral_memLp : ∀t,MemLp (J t) 2 μ
  approximation : ∃(Fn : ℕ→ℝ→Ω→ℝ) (Jn : ℕ→Icc (0:ℝ) d.T→Ω→ℝ),
    (∀n,d.IsUniformGridBracketDensityItoIntegral hT μ ℱ W θ (Fn n) (Jn n)) ∧
    (∀n,StronglyAdapted ℱ (Jn n)) ∧
    Tendsto (fun n=>∫w,(Fn n w.2 w.1-F w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ) atTop (𝓝 0) ∧
    ∀t,Tendsto (fun n=>∫ω,(Jn n t ω-J t ω)^2 ∂μ) atTop (𝓝 0)

/-- The terminal Cauchy estimate is derived from the actual bounded-integral
isometry, not supplied as a separate approximation hypothesis. -/
theorem boundedBracketItoFamily_exists_terminal_limit
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (θ : ℝ→Ω→ℝ) (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (Fn : ℕ→ℝ→Ω→ℝ) (Jn : ℕ→Icc (0:ℝ) d.T→Ω→ℝ)
    (hJn : ∀n,d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ (Fn n) (Jn n))
    (F : ℝ→Ω→ℝ) (hF : MemLp (fun w:Ω×ℝ=>F w.2 w.1) 2 (d.bracketEnergyMeasure μ θ))
    (he : Tendsto (fun n=>∫w,(Fn n w.2 w.1-F w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ) atTop (𝓝 0)) :
    ∃Y:Lp ℝ 2 μ,Tendsto
      (fun n=>((hJn n).integral_memLp ⟨d.T,hT.le,le_rfl⟩).toLp (Jn n ⟨d.T,hT.le,le_rfl⟩))
      atTop (𝓝 Y) := by
  let tT:Icc (0:ℝ) d.T:=⟨d.T,hT.le,le_rfl⟩
  let ν:=d.bracketEnergyMeasure μ θ
  have hfn n:=(hJn n).integrand_energy_memLp hθi
  have hc:∀ε>0,∃N,∀m≥N,∀n≥N,(∫ω,(Jn m tT ω-Jn n tT ω)^2 ∂μ)<ε := by
    intro ε hε
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp he (ε/5) (by positivity)
    refine ⟨N,?_⟩
    intro m hm n hn
    have hm':=hN m hm
    have hn':=hN n hn
    simp only [Real.dist_eq,sub_zero] at hm' hn'
    have hm':=(le_abs_self _).trans_lt hm'
    have hn':=(le_abs_self _).trans_lt hn'
    have hid:=(hJn m).terminal_difference_isometry (hT:=hT) (hJn n) hW hθm hθi hθn hQ hW2
    have hb:=integral_square_error_triangle ν
      (fun w:Ω×ℝ=>Fn m w.2 w.1) (fun w=>F w.2 w.1) (fun w=>Fn n w.2 w.1)
      (hfn m) hF (hfn n)
    have hswap:(∫w:Ω×ℝ,(F w.2 w.1-Fn n w.2 w.1)^2 ∂ν)=
        ∫w:Ω×ℝ,(Fn n w.2 w.1-F w.2 w.1)^2 ∂ν:=
      integral_congr_ae (ae_of_all _ (fun _=>sub_sq_comm _ _))
    rw [hswap] at hb
    change (∫ω,(Jn m ⟨d.T,hT.le,le_rfl⟩ ω-Jn n ⟨d.T,hT.le,le_rfl⟩ ω)^2 ∂μ)<ε
    rw [hid]
    linarith
  obtain ⟨Y,hY,-⟩:=exists_L2_limit_of_square_cauchy μ (fun n=>Jn n tT)
    (fun n=>(hJn n).integral_memLp tT) hc
  exact ⟨Y,hY⟩

/-- Continuous completion of bounded bracket-energy integrals. This generic
lemma is instantiated below with actual clipped progressive integrands. -/
theorem exists_continuous_finiteBracketEnergyItoIntegral
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (θ : ℝ→Ω→ℝ) (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (Fn : ℕ→ℝ→Ω→ℝ) (Jn : ℕ→Icc (0:ℝ) d.T→Ω→ℝ)
    (hJn : ∀n,d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ (Fn n) (Jn n))
    (hJM : ∀n,Martingale (Jn n) ℱ μ) (hJc : ∀n ω,Continuous (Jn n · ω))
    (F : ℝ→Ω→ℝ) (hFm : Measurable (fun w:ℝ×Ω=>F w.1 w.2))
    (hF : MemLp (fun w:Ω×ℝ=>F w.2 w.1) 2 (d.bracketEnergyMeasure μ θ))
    (he : Tendsto (fun n=>∫w,(Fn n w.2 w.1-F w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ) atTop (𝓝 0)) :
    ∃J:Icc (0:ℝ) d.T→Ω→ℝ,Martingale J ℱ μ ∧
      (∀ᵐω∂μ,Continuous (J · ω)) ∧ d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ F J ∧
      ∀t,Tendsto (fun n=>∫ω,(Jn n t ω-J t ω)^2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨Y,hY⟩:=d.boundedBracketItoFamily_exists_terminal_limit hT μ ℱ W hW
    θ hθm hθi hθn hQ hW2 Fn Jn hJn F hF he
  obtain ⟨J,hJM',hJcont,hJ2,hJl⟩:=continuous_martingale_limit_of_terminal_L2_limit μ ℱ Jn
    hJM (fun n=>(hJn n).integral_memLp) hJc ⟨d.T,hT.le,le_rfl⟩ (fun t=>t.2.2)
    (d.scalarNormalizationGrid hT.le) (fun n=>n+1) (d.scalarNormalizationGrid_monotone hT)
    (d.scalarNormalizationGrid_end hT) (d.scalarNormalizationGrid_approximates hT) Y hY
  exact ⟨J,hJM',hJcont,⟨hFm,hF,hJ2,Fn,Jn,hJn,fun n=>(hJM n).stronglyAdapted,he,hJl⟩,hJl⟩

theorem IsFiniteBracketEnergyItoIntegral.mono_filtration
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ 𝒢 : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {θ F : ℝ→Ω→ℝ} {J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ F J) (hle : ∀t,ℱ t≤𝒢 t) :
    d.IsFiniteBracketEnergyItoIntegral hT μ 𝒢 W θ F J := by
  obtain ⟨Fn,Jn,hJn,hJa,hE,hL⟩:=hJ.approximation
  exact ⟨hJ.integrand_measurable,hJ.integrand_memLp,hJ.integral_memLp,
    Fn,Jn,fun n=>(hJn n).mono_filtration hle,fun n t=>(hJa n t).mono (hle t),hE,hL⟩

theorem IsFiniteBracketEnergyItoIntegral.congr_integral
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {θ F : ℝ→Ω→ℝ} {J K : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ F J) (he : ∀t,J t=ᵐ[μ]K t) :
    d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ F K := by
  obtain ⟨Fn,Jn,hJn,hJa,hE,hL⟩:=hJ.approximation
  refine ⟨hJ.integrand_measurable,hJ.integrand_memLp,fun t=>(hJ.integral_memLp t).ae_eq (he t),
    Fn,Jn,hJn,hJa,hE,?_⟩
  intro t
  have hid (n:ℕ) : (∫ω,(Jn n t ω-K t ω)^2 ∂μ)=∫ω,(Jn n t ω-J t ω)^2 ∂μ:=
    integral_congr_ae ((he t).mono (fun ω hω=>by dsimp; rw [hω]))
  simpa only [hid] using hL t

/-- Unbounded progressive integrands with finite actual bracket energy have
a constructed continuous stochastic integral on the same space. No stochastic
integrals of the clips are assumed: they are built by the preceding theorem. -/
theorem progressive_exists_continuous_finiteBracketEnergy_integral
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
        (d.progressiveRealExtension hT.le U) (fun t ω=>B ω t) := by
  have hex (n:ℕ) : ∃Bn:Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable Bn ∧
      Martingale (fun t ω=>Bn ω t) (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsUniformGridBracketDensityItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W θ
        (fun s ω=>clip (n+1:ℝ) (d.progressiveRealExtension hT.le U s ω)) (fun t ω=>Bn ω t) := by
    have hp : IsStronglyProgressive ℱ (fun t ω=>clip (n+1:ℝ) (U t ω)):=
      fun t=>(continuous_clip (n+1:ℝ)).comp_stronglyMeasurable (hU t)
    obtain ⟨Bn,hBm,hBM,hBI,-⟩:=d.exists_variableBracket_integral_ae_continuous_driver hT μ ℱ W hW
      θ hθm hθi hθn hQ hW2 hWc _ hp (n+1:ℝ) (by positivity)
      (fun _ _=>clip_abs_le _ _ (by positivity))
    exact ⟨Bn,hBm,hBM,hBI⟩
  choose Bn hBm hBM hBI using hex
  obtain ⟨J,hJM,hJc,hJI,-⟩:=d.exists_continuous_finiteBracketEnergyItoIntegral hT μ
    (relativeCompletedFiltration μ ℱ) W (martingale_relativeCompleted μ ℱ W hW)
    θ hθm hθi hθn (martingale_relativeCompleted μ ℱ _ hQ) hW2
    (fun n s ω=>clip (n+1:ℝ) (d.progressiveRealExtension hT.le U s ω)) (fun n t ω=>Bn n ω t)
    hBI hBM (fun n ω=>(Bn n ω).continuous) (d.progressiveRealExtension hT.le U)
    (d.progressiveRealExtension_measurable hT.le ℱ U hU) hE (clip_square_error_tendsto _ _ hE)
  obtain ⟨B,hBm',hBe⟩:=exists_measurable_continuous_path_version μ d.T J
    (fun t=>((hJM.stronglyAdapted t).mono ((relativeCompletedFiltration μ ℱ).le t)).measurable) hJc
  have hBa : StronglyAdapted (relativeCompletedFiltration μ (relativeCompletedFiltration μ ℱ))
      (fun t ω=>B ω t) := by
    apply stronglyAdapted_relativeCompleted_of_ae μ (relativeCompletedFiltration μ ℱ) _
      (fun t=>(ContinuousMap.measurable_eval t).comp hBm')
    exact fun t=>(hJM.stronglyAdapted t).aestronglyMeasurable.congr
      (hBe.mono (fun ω hω=>(hω t).symm))
  simp only [relativeCompletedFiltration_idempotent] at hBa
  have he (t) : J t=ᵐ[μ](fun ω=>B ω t):=hBe.mono (fun ω hω=>(hω t).symm)
  exact ⟨B,hBm',hJM.congr hBa he,hJI.congr_integral he⟩

end OriginalLSVCoefficientValues
end
end LSV
