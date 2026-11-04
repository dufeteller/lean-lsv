import LSV.LocalizedCrossBracketPrefix
import LSV.LocalizedCrossCompensatorLimit
import LSV.LocalizedWeightedPrimitiveL1
import LSV.LocalizedVariableBracketCanonical

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Mixed compensator of the two actual completed bounded progressive
integrals. Only the driver's mixed quadratic martingale identity is an input;
the compensator of the integrals is derived from common predictable grids and
L²/L¹ passage to the limit, on the same space and filtration. -/
theorem boundedBracketIntegrals_actual_cross_compensator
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
    (hci:Integrable (fun w:Ω×ℝ=>c w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn:∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hηn:∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤η w.2 w.1)
    (hQM:Martingale (fun t ω=>(M t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hQN:Martingale (fun t ω=>(N t ω)^2-d.bracketDensityPrimitive η t ω) ℱ μ)
    (hC:Martingale (fun t ω=>M t ω*N t ω-d.bracketDensityPrimitive c t ω) ℱ μ)
    (hM2:∀t,MemLp (M t) 2 μ) (hN2:∀t,MemLp (N t) 2 μ)
    (U V J K:Icc (0:ℝ) d.T→Ω→ℝ)
    (hU:IsStronglyProgressive ℱ U) (hV:IsStronglyProgressive ℱ V)
    (CU CV:ℝ) (hCU:0≤CU) (hCV:0≤CV)
    (hbU:∀t ω,|U t ω|≤CU) (hbV:∀t ω,|V t ω|≤CV)
    (hJ:d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ M θ
      (d.progressiveRealExtension hT.le U) J)
    (hK:d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ N η
      (d.progressiveRealExtension hT.le V) K)
    (hJM:Martingale J ℱ μ) (hKM:Martingale K ℱ μ) :
    Martingale (fun t ω=>J t ω*K t ω-
      (∫s in Ioc 0 t.1,d.progressiveRealExtension hT.le U s ω*
        d.progressiveRealExtension hT.le V s ω*c s ω)) (relativeCompletedFiltration μ ℱ) μ := by
  let F:=d.progressiveRealExtension hT.le U
  let G:=d.progressiveRealExtension hT.le V
  let H:=d.predictablePastAverage hT.le U
  let L:=d.predictablePastAverage hT.le V
  let Fn:=fun n=>d.uniformStepField n (H n)
  let Gn:=fun n=>d.uniformStepField n (L n)
  let S:=fun n=>elementaryMartingaleProcess M (d.scalarNormalizationGrid hT.le n) (H n) (n+1)
  let R:=fun n=>elementaryMartingaleProcess N (d.scalarNormalizationGrid hT.le n) (L n) (n+1)
  let Cn:=fun n=>elementaryIntegralCrossCompensator (d.bracketDensityPrimitive c)
    (d.scalarNormalizationGrid hT.le n) (H n) (L n) (n+1)
  have hHa:=d.predictablePastAverage_adapted hT.le ℱ U hU
  have hLa:=d.predictablePastAverage_adapted hT.le ℱ V hV
  have hHb:=d.predictablePastAverage_bound hT U CU hCU hbU
  have hLb:=d.predictablePastAverage_bound hT V CV hCV hbV
  have hFm:Measurable (fun w:ℝ×Ω=>F w.1 w.2):=d.progressiveRealExtension_measurable hT.le ℱ U hU
  have hGm:Measurable (fun w:ℝ×Ω=>G w.1 w.2):=d.progressiveRealExtension_measurable hT.le ℱ V hV
  have hFnm n:Measurable (fun w:ℝ×Ω=>Fn n w.1 w.2):=
    d.uniformStepField_measurable n _ (fun k=>((hHa n k).mono (ℱ.le _)).measurable)
  have hGnm n:Measurable (fun w:ℝ×Ω=>Gn n w.1 w.2):=
    d.uniformStepField_measurable n _ (fun k=>((hLa n k).mono (ℱ.le _)).measurable)
  have hS2 (n t):MemLp (S n t) 2 μ:=elementaryMartingaleProcess_memLp_two μ M hM2 _ _ (n+1)
    (fun k _=>((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) CU (fun k _=>hHb n k) t
  have hR2 (n t):MemLp (R n t) 2 μ:=elementaryMartingaleProcess_memLp_two μ N hN2 _ _ (n+1)
    (fun k _=>((hLa n k).mono (ℱ.le _)).aestronglyMeasurable) CV (fun k _=>hLb n k) t
  have hCQ (n:ℕ):Martingale (fun t ω=>S n t ω*R n t ω-Cn n t ω) ℱ μ:=
    elementaryMartingaleProcess_product_compensated μ ℱ M N (d.bracketDensityPrimitive c)
      hM hN hC hM2 hN2 _ (d.scalarNormalizationGrid_monotone hT n)
      (H n) (L n) (hHa n) (hLa n) CU CV (hHb n) (hLb n) (n+1)
  have hCi (n t):Integrable (Cn n t) μ := by
    convert ((hS2 n t).integrable_mul (hR2 n t)).sub ((hCQ n).integrable t) using 1
    funext ω; dsimp only [Pi.sub_apply,Pi.mul_apply]; ring
  have hCe (n t):Cn n t=ᵐ[μ](fun ω=>∫s in Ioc 0 t.1,Fn n s ω*Gn n s ω*c s ω):=
    hci.prod_right_ae.mono (fun ω hω=>d.uniformStepField_prefix_crossBracket_energy hT c ω hω
      n (H n) (L n) CU CV (hHb n) (hLb n) t)
  have hcp (t:Icc (0:ℝ) d.T):Integrable (fun w:Ω×ℝ=>c w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 t.1))):=
    hci.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono
      (Ioc_subset_Ioc le_rfl t.2.2) le_rfl))
  have hFgi (t:Icc (0:ℝ) d.T):Integrable (fun w:Ω×ℝ=>F w.2 w.1*G w.2 w.1*c w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 t.1))) := by
    apply (hcp t).bdd_mul ((hFm.mul hGm).comp measurable_swap).aestronglyMeasurable
    refine ae_of_all _ (fun w=>?_)
    change |F w.2 w.1*G w.2 w.1|≤_
    rw [abs_mul]
    exact mul_le_mul (hbU _ w.1) (hbV _ w.1) (abs_nonneg _) hCU
  have hCL (t:Icc (0:ℝ) d.T):Tendsto (fun n=>∫ω,|Cn n t ω-
      (∫s in Ioc 0 t.1,F s ω*G s ω*c s ω)| ∂μ) atTop (𝓝 0) := by
    have he n:(∫ω,|Cn n t ω-(∫s in Ioc 0 t.1,F s ω*G s ω*c s ω)| ∂μ)=
        ∫ω,|(∫s in Ioc 0 t.1,Fn n s ω*Gn n s ω*c s ω)-
          (∫s in Ioc 0 t.1,F s ω*G s ω*c s ω)| ∂μ :=
      integral_congr_ae ((hCe n t).mono (fun _ h=>by dsimp only at h ⊢; rw [h]))
    simp only [he]
    apply bounded_fields_weighted_primitive_L1 μ (volume.restrict (Ioc 0 t.1))
      (fun n s ω=>Fn n s ω*Gn n s ω) (fun s ω=>F s ω*G s ω)
      (fun n=>(hFnm n).mul (hGnm n)) (hFm.mul hGm) (CU*CV)
      (fun n s ω=>by rw [abs_mul]; exact mul_le_mul (hHb n _ ω) (hLb n _ ω) (abs_nonneg _) hCU)
      (fun s ω=>by rw [abs_mul]; exact mul_le_mul (hbU _ ω) (hbV _ ω) (abs_nonneg _) hCU)
      c hcm (hcp t)
    intro ω
    have hle : ae (volume.restrict (Ioc (0:ℝ) t.1)) ≤ ae (volume.restrict (Ioc (0:ℝ) d.T)) :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.2.2) le_rfl)
    filter_upwards [(d.predictablePastAverage_ae_tendsto hT ℱ U hU CU hCU hbU ω).filter_mono hle,
      (d.predictablePastAverage_ae_tendsto hT ℱ V hV CV hCV hbV ω).filter_mono hle] with s hs ht
    exact hs.mul ht
  have hSL:=hJ.canonical_approximation (hT:=hT) hJM hM hθm hθi hθn hQM hM2 hU CU hCU hbU
  have hRL:=hK.canonical_approximation (hT:=hT) hKM hN hηm hηi hηn hQN hN2 hV CV hCV hbV
  obtain ⟨A,hAa,hAi,hAe,hAQ⟩:=exists_cross_compensator_of_L2_L1_limit μ ℱ S R Cn
    hS2 hR2 hCi hCQ J K (fun t ω=>∫s in Ioc 0 t.1,F s ω*G s ω*c s ω)
    hJM.stronglyAdapted hKM.stronglyAdapted hJ.integral_memLp hK.integral_memLp
    (fun t=>(hFgi t).integral_prod_left) hSL hRL hCL
  have hAa':StronglyAdapted (relativeCompletedFiltration μ ℱ)
      (fun t ω=>∫s in Ioc 0 t.1,F s ω*G s ω*c s ω) := by
    apply stronglyAdapted_relativeCompleted_of_ae μ ℱ _
    · intro t
      exact (((hFm.mul hGm).mul hcm).stronglyMeasurable.integral_prod_left').measurable
    · intro t
      exact (hAa t).aestronglyMeasurable.congr (hAe t)
  apply (martingale_relativeCompleted μ ℱ _ hAQ).congr
    (fun t=>((hJM.stronglyMeasurable t).mono (le_relativeCompletedFiltration μ ℱ t)).mul
      ((hKM.stronglyMeasurable t).mono (le_relativeCompletedFiltration μ ℱ t)) |>.sub (hAa' t))
  intro t
  exact (hAe t).mono (fun _ h=>by
    dsimp only [Pi.sub_apply,Pi.mul_apply] at h ⊢
    rw [h])

end OriginalLSVCoefficientValues
end
end LSV
