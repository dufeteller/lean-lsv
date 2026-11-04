import LSV.LocalizedStoppingL2Convergence
import LSV.LocalizedVariableBracketProgressive

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Two genuine bounded integrals of the same integrand have the same
martingale version at each deterministic time. -/
theorem IsUniformGridBracketDensityItoIntegral.eq_ae_of_martingale
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {θ F : ℝ→Ω→ℝ}
    {J K : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ F J)
    (hK : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ F K)
    (hJM : Martingale J ℱ μ) (hKM : Martingale K ℱ μ)
    (hW : Martingale W ℱ μ)
    (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) : J t=ᵐ[μ] K t := by
  have hz:=hJ.terminal_difference_isometry (hT:=hT) hK hW hθm hθi hθn hQ hW2
  simp only [sub_self,zero_pow (by norm_num : (2:ℕ)≠0),integral_zero] at hz
  have hb:=martingale_square_integral_mono μ ℱ (fun t ω=>J t ω-K t ω)
    (hJM.sub hKM) (fun t=>(hJ.integral_memLp t).sub (hK.integral_memLp t))
    t ⟨d.T,hT.le,le_rfl⟩ t.2.2
  rw [hz] at hb
  have he:=(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun _=>sq_nonneg _))
    ((hJ.integral_memLp t).sub (hK.integral_memLp t)).integrable_sq).mp
      (le_antisymm hb (integral_nonneg (fun _=>sq_nonneg _)))
  exact he.mono (fun _ h=>sub_eq_zero.mp (sq_eq_zero_iff.mp h))

/-- Every bounded progressive integral is approximated by the same delayed
averages. The stochastic-sum convergence is derived, not imposed. This
canonical sequence permits comparison of different stopped drivers. -/
theorem IsUniformGridBracketDensityItoIntegral.canonical_approximation
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {θ : ℝ→Ω→ℝ}
    {U J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ
      (d.progressiveRealExtension hT.le U) J)
    (hJM : Martingale J ℱ μ) (hW : Martingale W ℱ μ)
    (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (hU : IsStronglyProgressive ℱ U)
    (C : ℝ) (hC : 0≤C) (hb : ∀s ω,|U s ω|≤C) :
    ∀t,Tendsto (fun n=>∫ω,
      (elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n)
        (d.predictablePastAverage hT.le U n) (n+1) t ω-J t ω)^2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨K,hKM,hKI,hKl⟩:=d.exists_uniformGridBracketDensityItoIntegral_of_step_energy_and_limits
    hT μ ℱ W hW θ hθm hθi hθn hQ hW2
    (d.predictablePastAverage hT.le U) (fun _=>C) (fun _=>hC)
    (d.predictablePastAverage_adapted hT.le ℱ U hU)
    (d.predictablePastAverage_bound hT U C hC hb)
    (d.progressiveRealExtension hT.le U)
    (d.progressiveRealExtension_measurable hT.le ℱ U hU) C (fun _ ω=>hb _ ω)
    (d.predictablePastAverage_variableBracket_energy_tendsto hT μ ℱ U hU C hC hb θ hθm hθi)
  intro t
  have he:=hJ.eq_ae_of_martingale (hT:=hT) hKI hJM hKM hW hθm hθi hθn hQ hW2 t
  have hei (n:ℕ) : (∫ω,
      (elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n)
        (d.predictablePastAverage hT.le U n) (n+1) t ω-J t ω)^2 ∂μ)=
      ∫ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n)
        (d.predictablePastAverage hT.le U n) (n+1) t ω-K t ω)^2 ∂μ :=
    integral_congr_ae (he.mono (fun _ h=>by dsimp only; rw [h]))
  simpa only [hei] using hKl t

end OriginalLSVCoefficientValues
end
end LSV
