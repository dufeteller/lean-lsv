import LSV.LocalizedVariableBracketCompensatorConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Bounded progressive stochastic integration against an actual martingale
with an absolutely continuous random quadratic compensator. Both the integral
and its genuine weighted quadratic compensator are constructed from the same
predictable approximants. The density may vanish or be unbounded. -/
theorem exists_progressive_variableBracket_integral_with_compensator
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (θ : ℝ→Ω→ℝ) (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (C : ℝ) (hC : 0≤C) (hb : ∀s ω,|U s ω|≤C) :
    ∃J : Icc (0:ℝ) d.T→Ω→ℝ,Martingale J ℱ μ ∧
      d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ
        (d.progressiveRealExtension hT.le U) J ∧
      StronglyAdapted (relativeCompletedFiltration μ ℱ)
        (fun t ω=>∫s in Ioc 0 t.1,(d.progressiveRealExtension hT.le U s ω)^2*θ s ω) ∧
      Martingale (fun t ω=>(J t ω)^2-
        (∫s in Ioc 0 t.1,(d.progressiveRealExtension hT.le U s ω)^2*θ s ω))
        (relativeCompletedFiltration μ ℱ) μ := by
  let F:=d.progressiveRealExtension hT.le U
  let H:=d.predictablePastAverage hT.le U
  let Fn:=fun n=>d.uniformStepField n (H n)
  let S:=fun n=>elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n+1)
  let B:=fun n=>elementaryIntegralCompensator (d.bracketDensityPrimitive θ)
    (d.scalarNormalizationGrid hT.le n) (H n) (n+1)
  have hHa:=d.predictablePastAverage_adapted hT.le ℱ U hU
  have hHb:=d.predictablePastAverage_bound hT U C hC hb
  have hFm:Measurable (fun w:ℝ×Ω=>F w.1 w.2):=d.progressiveRealExtension_measurable hT.le ℱ U hU
  have hFnm (n:ℕ):Measurable (fun w:ℝ×Ω=>Fn n w.1 w.2):=
    d.uniformStepField_measurable n _ (fun k=>((hHa n k).mono (ℱ.le _)).measurable)
  obtain ⟨J,hJM,hJI,hJL⟩:=d.exists_uniformGridBracketDensityItoIntegral_of_step_energy_and_limits
    hT μ ℱ W hW θ hθm hθi hθn hQ hW2 H (fun _=>C) (fun _=>hC)
    hHa hHb F hFm C (fun _ ω=>hb _ ω)
    (d.predictablePastAverage_variableBracket_energy_tendsto hT μ ℱ U hU C hC hb θ hθm hθi)
  have hS2 (n t) : MemLp (S n t) 2 μ:=elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
    (fun k _=>((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) C (fun k _=>hHb n k) t
  have hSQ (n:ℕ) : Martingale (fun t ω=>(S n t ω)^2-B n t ω) ℱ μ:=
    elementaryMartingaleProcess_square_compensated μ ℱ W (d.bracketDensityPrimitive θ) hW hQ hW2
      _ (d.scalarNormalizationGrid_monotone hT n) _ (hHa n) C hC (hHb n) (n+1)
  have hBi (n t) : Integrable (B n t) μ := by
    convert (hS2 n t).integrable_sq.sub ((hSQ n).integrable t) using 1
    funext ω; dsimp only [Pi.sub_apply]; ring
  have hBe (n t) : B n t=ᵐ[μ](fun ω=>∫s in Ioc 0 t.1,(Fn n s ω)^2*θ s ω) :=
    hθi.prod_right_ae.mono (fun ω hω=>d.uniformStepField_prefix_variableBracket_energy
      hT θ ω hω n (H n) C (hHb n) t)
  have hθprefix (t:Icc (0:ℝ) d.T):Integrable (fun w:Ω×ℝ=>θ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 t.1))):=
    hθi.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono
      (Ioc_subset_Ioc le_rfl t.2.2) le_rfl))
  have hFi (t:Icc (0:ℝ) d.T):Integrable (fun w:Ω×ℝ=>(F w.2 w.1)^2*θ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 t.1))) := by
    apply (hθprefix t).bdd_mul ((hFm.comp measurable_swap).pow_const 2).aestronglyMeasurable
    exact ae_of_all _ (fun w=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      change (F w.2 w.1)^2≤C^2
      simpa only [sq_abs,F,progressiveRealExtension] using pow_le_pow_left₀ (abs_nonneg _) (hb _ w.1) 2)
  have hBL (t:Icc (0:ℝ) d.T) : Tendsto (fun n=>∫ω,|B n t ω-
      (∫s in Ioc 0 t.1,(F s ω)^2*θ s ω)| ∂μ) atTop (𝓝 0) := by
    have he (n:ℕ) : (∫ω,|B n t ω-(∫s in Ioc 0 t.1,(F s ω)^2*θ s ω)| ∂μ)=
        ∫ω,|(∫s in Ioc 0 t.1,(Fn n s ω)^2*θ s ω)-(∫s in Ioc 0 t.1,(F s ω)^2*θ s ω)| ∂μ :=
      integral_congr_ae ((hBe n t).mono (fun ω hω=>by dsimp; rw [hω]))
    simp only [he]
    apply bounded_fields_weighted_primitive_square_L1 μ (volume.restrict (Ioc 0 t.1)) Fn F
      hFnm hFm C (fun n s ω=>hHb n _ ω) (fun s ω=>hb _ ω) θ hθm (hθprefix t)
    intro ω
    exact (d.predictablePastAverage_ae_tendsto hT ℱ U hU C hC hb ω).filter_mono
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.2.2) le_rfl))
  obtain ⟨A,hAa,hAi,hAe,hAM⟩:=exists_square_compensator_of_L2_L1_limit μ ℱ S B
    hS2 hBi hSQ J (fun t ω=>∫s in Ioc 0 t.1,(F s ω)^2*θ s ω) hJM.stronglyAdapted
    hJI.integral_memLp (fun t=>(hFi t).integral_prod_left) hJL hBL
  have hAa' : StronglyAdapted (relativeCompletedFiltration μ ℱ)
      (fun t ω=>∫s in Ioc 0 t.1,(F s ω)^2*θ s ω) := by
    apply stronglyAdapted_relativeCompleted_of_ae μ ℱ _
    · intro t
      exact ((hFm.pow_const 2).mul hθm).stronglyMeasurable.integral_prod_left'.measurable
    · intro t
      exact (hAa t).aestronglyMeasurable.congr (hAe t)
  refine ⟨J,hJM,hJI,hAa',?_⟩
  apply (martingale_relativeCompleted μ ℱ _ hAM).congr
    (fun t=>((hJM.stronglyAdapted t).mono (le_relativeCompletedFiltration μ ℱ t)).pow 2 |>.sub (hAa' t))
  intro t
  exact (hAe t).mono (fun ω hω=>by dsimp; rw [hω])

end OriginalLSVCoefficientValues
end
end LSV
