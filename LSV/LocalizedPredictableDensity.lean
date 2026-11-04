import LSV.LocalizedPredictableAverages

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Actual energy convergence of the constructed delayed adapted averages,
for every probability space and every bounded progressively measurable field. -/
theorem predictablePastAverage_energy_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (C : ℝ) (hC : 0≤C) (hb : ∀s ω,|U s ω|≤C) :
    Tendsto (fun n=>∫ω,(∫s in Ioc 0 d.T,
      (d.uniformStepField n (d.predictablePastAverage hT.le U n) s ω-
        d.progressiveRealExtension hT.le U s ω)^2) ∂μ) atTop (𝓝 0) := by
  let E:=fun n s ω=>(d.uniformStepField n (d.predictablePastAverage hT.le U n) s ω-
    d.progressiveRealExtension hT.le U s ω)^2
  have hm (n : ℕ) : Measurable (fun w : ℝ×Ω=>E n w.1 w.2) :=
    ((d.uniformStepField_measurable n _ (fun k=>
      ((d.predictablePastAverage_adapted hT.le ℱ U hU n k).mono (ℱ.le _)).measurable)).sub
      (d.progressiveRealExtension_measurable hT.le ℱ U hU)).pow_const 2
  have hEn (n s ω) : 0≤E n s ω := sq_nonneg _
  have hEb (n s ω) : E n s ω≤4*C^2 := by
    have hd:|d.uniformStepField n (d.predictablePastAverage hT.le U n) s ω-
        d.progressiveRealExtension hT.le U s ω|≤C+C :=
      (abs_sub _ _).trans (add_le_add (d.predictablePastAverage_bound hT U C hC hb n _ ω) (hb _ ω))
    have hsq:=pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hsq
    dsimp [E]
    nlinarith
  have hi (n : ℕ) (ω : Ω) : Integrable (E n · ω) (volume.restrict (Ioc 0 d.T)) :=
    Integrable.mono' (integrable_const (4*C^2))
      ((hm n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ (fun s=>by rw [Real.norm_eq_abs,abs_of_nonneg (hEn n s ω)];exact hEb n s ω))
  have ht (ω : Ω) : Tendsto (fun n=>∫s in Ioc 0 d.T,E n s ω) atTop (𝓝 0) := by
    have h:=tendsto_integral_of_dominated_convergence
      (μ:=volume.restrict (Ioc 0 d.T)) (F:=fun n s=>E n s ω) (f:=fun _=>(0:ℝ))
      (fun _=>4*C^2)
      (fun n=>((hm n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (integrable_const _) (fun n=>ae_of_all _ (fun s=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (hEn n s ω)];exact hEb n s ω)) ?_
    · simpa only [integral_zero] using h
    · filter_upwards [d.predictablePastAverage_ae_tendsto hT ℱ U hU C hC hb ω] with s hs
      simpa only [E,sub_self,zero_pow (by norm_num : (2:ℕ)≠0)] using
        (hs.sub_const (d.progressiveRealExtension hT.le U s ω)).pow 2
  have hIb (n : ℕ) (ω : Ω) : (∫s in Ioc 0 d.T,E n s ω)≤4*C^2*d.T := by
    have h:=integral_mono_ae (hi n ω) (integrable_const (4*C^2))
      (ae_of_all _ (fun s=>hEb n s ω))
    simpa only [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
      Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hT.le,mul_comm] using h
  have h:=tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n ω=>∫s in Ioc 0 d.T,E n s ω) (f:=fun _=>(0:ℝ)) (fun _=>4*C^2*d.T)
    (fun n=>(hm n).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
    (integrable_const _) (fun n=>ae_of_all _ (fun ω=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (hEn n · ω))];exact hIb n ω))
    (ae_of_all _ ht)
  simpa only [integral_zero] using h

/-- Bounded stochastic integration from progressive measurability alone. All
adapted step processes, terminal integrals and convergence are constructed. -/
theorem exists_uniformGridItoIntegral_of_progressive
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (C : ℝ) (hC : 0≤C) (hb : ∀s ω,|U s ω|≤C) :
    ∃J : Icc (0:ℝ) d.T→Ω→ℝ,Martingale J ℱ μ ∧
      d.IsUniformGridItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le U) J := by
  apply d.exists_uniformGridItoIntegral_of_step_energy hT μ ℱ W hW hQ hW2
    (d.predictablePastAverage hT.le U) (fun _=>C) (fun _=>hC)
    (d.predictablePastAverage_adapted hT.le ℱ U hU)
    (d.predictablePastAverage_bound hT U C hC hb)
    (d.progressiveRealExtension hT.le U)
    (d.progressiveRealExtension_measurable hT.le ℱ U hU) C (fun s ω=>hb _ ω)
  exact d.predictablePastAverage_energy_tendsto hT μ ℱ U hU C hC hb

end OriginalLSVCoefficientValues
end
end LSV
