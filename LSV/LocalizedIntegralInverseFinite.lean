import LSV.LocalizedIntegralUnitField
import LSV.LocalizedFiniteCrossCompensator
import LSV.LocalizedVariableBracketFiniteCompensator
import LSV.LocalizedWeightedEnergyStops

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A finite-energy integral with an invertible progressive integrand can
be inverted on the same probability space. The inverse integral is genuinely
constructed; its equality with the original driver follows from the three
actual compensators and the zero square of their difference. -/
theorem finiteBracketIntegral_inverse
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M W:Icc (0:ℝ) d.T→Ω→ℝ) (θ:ℝ→Ω→ℝ)
    (hM:Martingale M ℱ μ) (hW:Martingale W ℱ μ)
    (hMc:∀ω,Continuous (M · ω)) (hWc:∀ω,Continuous (W · ω))
    (hM0:M ⊥=ᵐ[μ]0) (hM2:∀t,MemLp (M t) 2 μ)
    (hθm:Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi:Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn:∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQM:Martingale (fun t ω=>(M t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (U V:Icc (0:ℝ) d.T→Ω→ℝ)
    (hU:IsStronglyProgressive ℱ U) (hV:IsStronglyProgressive ℱ V)
    (hUV:∀t ω,U t ω*V t ω=1)
    (hWI:d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ M θ
      (d.progressiveRealExtension hT.le U) W) :
    d.IsFiniteBracketEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
      (fun s ω=>(d.progressiveRealExtension hT.le U s ω)^2*θ s ω)
      (d.progressiveRealExtension hT.le V) M := by
  let 𝒢:=relativeCompletedFiltration μ ℱ
  let F:=d.progressiveRealExtension hT.le U
  let G:=d.progressiveRealExtension hT.le V
  let η:=fun s ω=>(F s ω)^2*θ s ω
  let c:=fun s ω=>F s ω*θ s ω
  have hFm:=d.progressiveRealExtension_measurable hT.le ℱ U hU
  have hGm:=d.progressiveRealExtension_measurable hT.le ℱ V hV
  have hηm:Measurable (fun w:ℝ×Ω=>η w.1 w.2):=(hFm.pow_const 2).mul hθm
  have hcm:Measurable (fun w:ℝ×Ω=>c w.1 w.2):=hFm.mul hθm
  have hFG (s ω):F s ω*G s ω=1:=hUV _ _
  have hηi:Integrable (fun w:Ω×ℝ=>η w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))):=
    d.bracketEnergy_memLp_integrable_square μ θ F hθm hθn hWI.integrand_memLp
  have hηn:∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤η w.2 w.1:=
    hθn.mono (fun w hw=>mul_nonneg (sq_nonneg _) hw)
  have henergy (s ω):(G s ω)^2*η s ω=θ s ω := by
    calc
      _=(F s ω*G s ω)^2*θ s ω:=by dsimp only [η];ring
      _=θ s ω:=by rw [hFG];ring
  have hcross (s ω):G s ω*c s ω=θ s ω := by
    calc
      _=(F s ω*G s ω)*θ s ω:=by dsimp only [c];ring
      _=θ s ω:=by rw [hFG,one_mul]
  have hunit:=d.unitField_isFiniteBracketEnergyIntegral hT μ ℱ M θ hM.stronglyAdapted hM2 hM0 hθi
  have hPSDs:∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),
      0≤θ w.2 w.1 ∧ 0≤θ w.2 w.1 ∧ (θ w.2 w.1)^2≤θ w.2 w.1*θ w.2 w.1:=
    hθn.mono (fun w hw=>⟨hw,hw,by nlinarith⟩)
  have hWQ0:Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive η t ω) 𝒢 μ := by
    have hh:=(d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ M M θ θ θ hM hM
      hθm hθm hθm hθi hθi hPSDs hQM hQM (by simpa only [pow_two] using hQM)
      hM2 hM2 hMc hMc U U W W hU hU hWI hWI hW hW).2
    simpa only [pow_two,bracketDensityPrimitive,η,F,mul_assoc] using hh
  obtain ⟨hci0,hMW0⟩:=d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ M M θ θ θ hM hM
    hθm hθm hθm hθi hθi hPSDs hQM hQM (by simpa only [pow_two] using hQM)
    hM2 hM2 hMc hMc (fun _ _=>1) U M W (fun _=>stronglyMeasurable_const) hU hunit hWI hM hW
  have hci:Integrable (fun w:Ω×ℝ=>c w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))):=by
    simpa only [progressiveRealExtension,one_mul,c,F] using hci0
  have hMW:Martingale (fun t ω=>M t ω*W t ω-d.bracketDensityPrimitive c t ω) 𝒢 μ:=by
    simpa only [bracketDensityPrimitive,progressiveRealExtension,one_mul,c,F] using hMW0
  have hVG:IsStronglyProgressive 𝒢 V:=fun t=>(hV t).mono
    (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hME:Martingale M 𝒢 μ:=martingale_relativeCompleted μ ℱ M hM
  have hWE:Martingale W 𝒢 μ:=martingale_relativeCompleted μ ℱ W hW
  have hVη:MemLp (fun w:Ω×ℝ=>G w.2 w.1) 2 (d.bracketEnergyMeasure μ η):=
    d.bracketEnergy_memLp_of_integrable_square μ η G hηm hGm hηn (by simpa only [henergy] using hθi)
  obtain ⟨N,hNm,hNM,hNI,hNQ,-⟩:=d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    hT μ 𝒢 W hWE η hηm hηi hηn hWQ0 hWI.integral_memLp (ae_of_all _ hWc) V hVG hVη
  have hcomplete:relativeCompletedFiltration μ 𝒢=𝒢:=relativeCompletedFiltration_idempotent μ ℱ
  rw [hcomplete] at hNM hNI hNQ
  have hNQ':Martingale (fun t ω=>(N ω t)^2-d.bracketDensityPrimitive θ t ω) 𝒢 μ := by
    simpa only [bracketDensityPrimitive,←show G=d.progressiveRealExtension hT.le V from rfl,henergy] using hNQ
  have hPSD:∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),
      0≤θ w.2 w.1 ∧ 0≤η w.2 w.1 ∧ (c w.2 w.1)^2≤θ w.2 w.1*η w.2 w.1 := by
    filter_upwards [hθn,hηn] with w ht he
    refine ⟨ht,he,?_⟩
    dsimp only [c,η]
    nlinarith
  have hQM':Martingale (fun t ω=>(M t ω)^2-d.bracketDensityPrimitive θ t ω) 𝒢 μ:=
    martingale_relativeCompleted μ ℱ _ hQM
  have hMN0:=(d.finiteBracketIntegrals_actual_cross_compensator hT μ 𝒢 M W θ η c hME hWE
    hθm hηm hcm hθi hηi hPSD hQM' hWQ0 hMW hM2 hWI.integral_memLp hMc hWc
    (fun _ _=>1) V M (fun t ω=>N ω t) (fun _=>stronglyMeasurable_const) hVG
    (hunit.mono_filtration (le_relativeCompletedFiltration μ ℱ)) hNI hME hNM).2
  rw [hcomplete] at hMN0
  have hMN:Martingale (fun t ω=>M t ω*N ω t-d.bracketDensityPrimitive θ t ω) 𝒢 μ := by
    change Martingale (fun t ω=>M t ω*N ω t-
      (∫s in Ioc 0 t.1,1*G s ω*c s ω)) 𝒢 μ at hMN0
    simpa only [one_mul,hcross,bracketDensityPrimitive] using hMN0
  have he:∀ᵐω∂μ,∀t,M t ω=N ω t := by
    apply martingales_eq_of_common_compensator μ 𝒢 M (fun t ω=>N ω t)
      (d.bracketDensityPrimitive θ) hQM' hNQ' hMN
      (hM0.trans hNI.initial_zero.symm) (ae_of_all _ hMc) (ae_of_all _ (fun ω=>(N ω).continuous))
  exact hNI.congr_integral (fun t=>he.mono (fun _ h=>(h t).symm))

end OriginalLSVCoefficientValues
end
end LSV
