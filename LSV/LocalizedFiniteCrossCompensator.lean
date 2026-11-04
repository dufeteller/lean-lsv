import LSV.LocalizedBoundedCrossCompensator
import LSV.LocalizedCrossEnergy
import LSV.LocalizedFiniteBracketDriverCompatibility

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The genuine cross compensator for two unbounded progressive integrals.
Its integrability follows from positivity of the original two-dimensional
bracket matrix and the two separate finite energies. Both clipped integral
families and all convergence are constructed in this proof. -/
theorem finiteBracketIntegrals_actual_cross_compensator
    (d:OriginalLSVCoefficientValues) (hT:0<d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M N:Icc (0:ℝ) d.T→Ω→ℝ) (θ η c:ℝ→Ω→ℝ)
    (hM:Martingale M ℱ μ) (hN:Martingale N ℱ μ)
    (hθm:Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hηm:Measurable (fun w:ℝ×Ω=>η w.1 w.2))
    (hcm:Measurable (fun w:ℝ×Ω=>c w.1 w.2))
    (hθi:Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hηi:Integrable (fun w:Ω×ℝ=>η w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hpos:∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),
      0≤θ w.2 w.1 ∧ 0≤η w.2 w.1 ∧ (c w.2 w.1)^2≤θ w.2 w.1*η w.2 w.1)
    (hQM:Martingale (fun t ω=>(M t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hQN:Martingale (fun t ω=>(N t ω)^2-d.bracketDensityPrimitive η t ω) ℱ μ)
    (hC:Martingale (fun t ω=>M t ω*N t ω-d.bracketDensityPrimitive c t ω) ℱ μ)
    (hM2:∀t,MemLp (M t) 2 μ) (hN2:∀t,MemLp (N t) 2 μ)
    (hMc:∀ω,Continuous (M · ω)) (hNc:∀ω,Continuous (N · ω))
    (U V J K:Icc (0:ℝ) d.T→Ω→ℝ)
    (hU:IsStronglyProgressive ℱ U) (hV:IsStronglyProgressive ℱ V)
    (hJ:d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ M θ
      (d.progressiveRealExtension hT.le U) J)
    (hK:d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ N η
      (d.progressiveRealExtension hT.le V) K)
    (hJM:Martingale J ℱ μ) (hKM:Martingale K ℱ μ) :
    Integrable (fun w:Ω×ℝ=>d.progressiveRealExtension hT.le U w.2 w.1*
      d.progressiveRealExtension hT.le V w.2 w.1*c w.2 w.1)
        (μ.prod (volume.restrict (Ioc 0 d.T))) ∧
    Martingale (fun t ω=>J t ω*K t ω-
      (∫s in Ioc 0 t.1,d.progressiveRealExtension hT.le U s ω*
        d.progressiveRealExtension hT.le V s ω*c s ω)) (relativeCompletedFiltration μ ℱ) μ := by
  let 𝒢:=relativeCompletedFiltration μ ℱ
  let F:=d.progressiveRealExtension hT.le U
  let G:=d.progressiveRealExtension hT.le V
  let ν:=μ.prod (volume.restrict (Ioc 0 d.T))
  have hθn:=hpos.mono (fun _ h=>h.1)
  have hηn:=hpos.mono (fun _ h=>h.2.1)
  have hci:Integrable (fun w:Ω×ℝ=>c w.2 w.1) ν := by
    have hh:=(mixed_weighted_energy_integrable ν (fun _=>1) (fun _=>1)
      (fun w=>θ w.2 w.1) (fun w=>η w.2 w.1) (fun w=>c w.2 w.1)
      measurable_const measurable_const (hcm.comp measurable_swap)
      (by simpa using hθi) (by simpa using hηi) hpos).1
    simpa only [one_mul] using hh
  have hFm:=d.progressiveRealExtension_measurable hT.le ℱ U hU
  have hGm:=d.progressiveRealExtension_measurable hT.le ℱ V hV
  have hFi:=d.bracketEnergy_memLp_integrable_square μ θ F hθm hθn hJ.integrand_memLp
  have hGi:=d.bracketEnergy_memLp_integrable_square μ η G hηm hηn hK.integrand_memLp
  have hFGi:Integrable (fun w:Ω×ℝ=>F w.2 w.1*G w.2 w.1*c w.2 w.1) ν :=
    (mixed_weighted_energy_integrable ν (fun w=>F w.2 w.1) (fun w=>G w.2 w.1)
      (fun w=>θ w.2 w.1) (fun w=>η w.2 w.1) (fun w=>c w.2 w.1)
      (hFm.comp measurable_swap) (hGm.comp measurable_swap) (hcm.comp measurable_swap)
      hFi hGi hpos).1
  refine ⟨hFGi,?_⟩
  obtain ⟨Jn,-,hJnM,hJn,hJl⟩:=hJ.exists_continuous_clip_approximation
    (hT:=hT) hM hθm hθi hθn hQM hM2 hMc hU
  obtain ⟨Kn,-,hKnM,hKn,hKl⟩:=hK.exists_continuous_clip_approximation
    (hT:=hT) hN hηm hηi hηn hQN hN2 hNc hV
  let Cn:=fun (n:ℕ) (t:Icc (0:ℝ) d.T) ω=>
    ∫s in Ioc 0 t.1,clip (n+1:ℝ) (F s ω)*clip (n+1:ℝ) (G s ω)*c s ω
  have hUG:IsStronglyProgressive 𝒢 U:=fun t=>
    (hU t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hVG:IsStronglyProgressive 𝒢 V:=fun t=>
    (hV t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hJM':Martingale J 𝒢 μ:=martingale_relativeCompleted μ ℱ J hJM
  have hKM':Martingale K 𝒢 μ:=martingale_relativeCompleted μ ℱ K hKM
  have hCQ (n:ℕ):Martingale (fun t ω=>Jn n ω t*Kn n ω t-Cn n t ω) 𝒢 μ := by
    have hh:=d.boundedBracketIntegrals_actual_cross_compensator hT μ 𝒢 M N θ η c
      (martingale_relativeCompleted μ ℱ M hM) (martingale_relativeCompleted μ ℱ N hN)
      hθm hηm hcm hθi hηi hci hθn hηn
      (martingale_relativeCompleted μ ℱ _ hQM) (martingale_relativeCompleted μ ℱ _ hQN)
      (martingale_relativeCompleted μ ℱ _ hC) hM2 hN2
      (fun t ω=>clip (n+1:ℝ) (U t ω)) (fun t ω=>clip (n+1:ℝ) (V t ω))
      (fun t ω=>Jn n ω t) (fun t ω=>Kn n ω t)
      (fun t=>(continuous_clip (n+1:ℝ)).comp_stronglyMeasurable (hUG t))
      (fun t=>(continuous_clip (n+1:ℝ)).comp_stronglyMeasurable (hVG t))
      (n+1:ℝ) (n+1:ℝ) (by positivity) (by positivity)
      (fun _ _=>clip_abs_le _ _ (by positivity)) (fun _ _=>clip_abs_le _ _ (by positivity))
      (hJn n) (hKn n) (hJnM n) (hKnM n)
    simpa only [𝒢,relativeCompletedFiltration_idempotent,Cn,F,G,progressiveRealExtension] using hh
  have hCi (n t):Integrable (Cn n t) μ := by
    convert (((hJn n).integral_memLp t).integrable_mul ((hKn n).integral_memLp t)).sub ((hCQ n).integrable t) using 1
    funext ω; dsimp only [Pi.sub_apply,Pi.mul_apply]; ring
  have hFgp (t:Icc (0:ℝ) d.T):Integrable (fun w:Ω×ℝ=>F w.2 w.1*G w.2 w.1*c w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 t.1))):=
    hFGi.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono
      (Ioc_subset_Ioc le_rfl t.2.2) le_rfl))
  have hCL (t:Icc (0:ℝ) d.T):Tendsto (fun n=>∫ω,|Cn n t ω-
      (∫s in Ioc 0 t.1,F s ω*G s ω*c s ω)| ∂μ) atTop (𝓝 0):=
    clip_weighted_primitive_product_L1 μ (volume.restrict (Ioc 0 t.1)) F G c hFm hGm hcm (hFgp t)
  have hJlt (t:Icc (0:ℝ) d.T):Tendsto (fun n=>∫ω,(Jn n ω t-J t ω)^2 ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun _=>integral_nonneg (fun _=>sq_nonneg _)) _ hJl
    intro n
    exact martingale_square_integral_mono μ 𝒢 (fun t ω=>Jn n ω t-J t ω)
      ((hJnM n).sub hJM') (fun t=>((hJn n).integral_memLp t).sub (hJ.integral_memLp t))
      t ⟨d.T,hT.le,le_rfl⟩ t.2.2
  have hKlt (t:Icc (0:ℝ) d.T):Tendsto (fun n=>∫ω,(Kn n ω t-K t ω)^2 ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun _=>integral_nonneg (fun _=>sq_nonneg _)) _ hKl
    intro n
    exact martingale_square_integral_mono μ 𝒢 (fun t ω=>Kn n ω t-K t ω)
      ((hKnM n).sub hKM') (fun t=>((hKn n).integral_memLp t).sub (hK.integral_memLp t))
      t ⟨d.T,hT.le,le_rfl⟩ t.2.2
  obtain ⟨A,hAa,-,hAe,hAQ⟩:=exists_cross_compensator_of_L2_L1_limit μ 𝒢
    (fun n t ω=>Jn n ω t) (fun n t ω=>Kn n ω t) Cn
    (fun n=>(hJn n).integral_memLp) (fun n=>(hKn n).integral_memLp) hCi hCQ
    J K (fun t ω=>∫s in Ioc 0 t.1,F s ω*G s ω*c s ω)
    hJM'.stronglyAdapted hKM'.stronglyAdapted hJ.integral_memLp hK.integral_memLp
    (fun t=>(hFgp t).integral_prod_left) hJlt hKlt hCL
  have hAa':StronglyAdapted 𝒢 (fun t ω=>∫s in Ioc 0 t.1,F s ω*G s ω*c s ω) := by
    have hh:=stronglyAdapted_relativeCompleted_of_ae μ 𝒢
      (fun t ω=>∫s in Ioc 0 t.1,F s ω*G s ω*c s ω)
      (fun t=>(((hFm.mul hGm).mul hcm).stronglyMeasurable.integral_prod_left').measurable)
      (fun t=>(hAa t).aestronglyMeasurable.congr (hAe t))
    simpa only [𝒢,relativeCompletedFiltration_idempotent] using hh
  apply hAQ.congr (fun t=>(hJM'.stronglyMeasurable t).mul (hKM'.stronglyMeasurable t) |>.sub (hAa' t))
  intro t
  exact (hAe t).mono (fun _ h=>by dsimp only [Pi.sub_apply,Pi.mul_apply] at h ⊢; rw [h])

end OriginalLSVCoefficientValues
end
end LSV
