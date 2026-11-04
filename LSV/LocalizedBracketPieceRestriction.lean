import LSV.LocalizedLocalDriverCompatibility

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Restrict a constructed local piece to any smaller stopping time. The
new integral is constructed from its stopped driver; no stopped-integral
identity or existence is supplied as an assumption. -/
theorem LocalizedBracketIntegralPiece.exists_at_smaller_stop
    {d:OriginalLSVCoefficientValues} {hT:0<d.T}
    {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}
    (hcomplete:relativeCompletedFiltration μ ℱ=ℱ)
    {M A U:Icc (0:ℝ) d.T→Ω→ℝ} {θ:ℝ→Ω→ℝ}
    {σ τ:Ω→Icc (0:ℝ) d.T} {B:Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (hB:d.LocalizedBracketIntegralPiece hT.le μ ℱ M
      (d.progressiveRealExtension hT.le U) θ σ B)
    (hMc:∀ω,Continuous (M · ω)) (hAa:StronglyAdapted ℱ A)
    (hAc:∀ω,Continuous (A · ω))
    (hAe:∀ᵐω∂μ,∀t,A t ω=d.bracketDensityPrimitive θ t ω)
    (hU:IsStronglyProgressive ℱ U)
    (hθm:Measurable (fun w:ℝ×Ω=>θ w.1 w.2)) (hθn:∀s ω,0≤θ s ω)
    (hσ:IsStoppingTime ℱ (fun ω=>(σ ω:WithTop (Icc (0:ℝ) d.T))))
    (hτ:IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))))
    (hst:∀ω,τ ω≤σ ω) :
    ∃C:Ω→C(Icc (0:ℝ) d.T,ℝ),
      d.LocalizedBracketIntegralPiece hT.le μ ℱ M
        (d.progressiveRealExtension hT.le U) θ τ C := by
  letI : Fact ((0:ℝ)≤d.T):=⟨hT.le⟩
  let F:=d.progressiveRealExtension hT.le U
  have hσm:=d.finite_stoppingTime_measurable ℱ σ hσ
  have hτm:=d.finite_stoppingTime_measurable ℱ τ hτ
  have hθσm:=d.stoppedBracketDensity_measurable θ hθm σ hσm
  have hθτm:=d.stoppedBracketDensity_measurable θ hθm τ hτm
  have hθσn (s:ℝ) (ω:Ω):0≤d.stoppedBracketDensity θ σ s ω:=
    indicator_nonneg (fun _ _=>hθn _ _) _
  have hθτn (s:ℝ) (ω:Ω):0≤d.stoppedBracketDensity θ τ s ω:=
    indicator_nonneg (fun _ _=>hθn _ _) _
  have hθle (s:ℝ) (ω:Ω):d.stoppedBracketDensity θ τ s ω≤d.stoppedBracketDensity θ σ s ω := by
    classical
    by_cases hs:s≤(τ ω).1
    · have hs':s≤(σ ω).1:=hs.trans (hst ω)
      simp only [stoppedBracketDensity,indicator_of_mem (show s∈Iic (τ ω).1 from hs),
        indicator_of_mem (show s∈Iic (σ ω).1 from hs'),le_refl]
    · rw [show d.stoppedBracketDensity θ τ s ω=0 from
        indicator_of_notMem (show s∉Iic (τ ω).1 from hs) _]
      exact hθσn s ω
  have hθτi:Integrable (fun w:Ω×ℝ=>d.stoppedBracketDensity θ τ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) :=
    hB.density_integrable.mono' (hθτm.comp measurable_swap).aestronglyMeasurable
      (ae_of_all _ (fun w=>by rw [Real.norm_of_nonneg (hθτn _ _)];exact hθle _ _))
  have hFm:=d.progressiveRealExtension_measurable hT.le ℱ U hU
  have hEi:=d.bracketEnergy_memLp_integrable_square μ (d.stoppedBracketDensity θ σ) F
    hθσm (ae_of_all _ (fun w=>hθσn _ _)) hB.integral_property.integrand_memLp
  have hEτi:Integrable (fun w:Ω×ℝ=>(F w.2 w.1)^2*d.stoppedBracketDensity θ τ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) :=
    hEi.mono' (((hFm.pow_const 2).mul hθτm).comp measurable_swap).aestronglyMeasurable
      (ae_of_all _ (fun w=>by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hθτn _ _))]
        exact mul_le_mul_of_nonneg_left (hθle _ _) (sq_nonneg _)))
  have hEτ:=d.bracketEnergy_memLp_of_integrable_square μ (d.stoppedBracketDensity θ τ) F
    hθτm hFm (ae_of_all _ (fun w=>hθτn _ _)) hEτi
  have he (t:Icc (0:ℝ) d.T) (ω:Ω):min (min t (τ ω)) (σ ω)=min t (τ ω):=
    min_eq_left ((min_le_right _ _).trans (hst ω))
  have hMt:=d.continuous_martingale_stopped hT μ ℱ _ hB.driver_martingale
    (fun ω=>(hMc ω).comp (continuous_id.min continuous_const)) τ hτ
  simp only [he] at hMt
  have hM2 (t:Icc (0:ℝ) d.T):MemLp (fun ω=>M (min t (τ ω)) ω) 2 μ := by
    have hh:=d.continuous_martingale_stopping_square_le hT μ ℱ
      (fun t ω=>M (min t (σ ω)) ω) hB.driver_martingale
      (fun ω=>(hMc ω).comp (continuous_id.min continuous_const))
      (hB.driver_memLp ⟨d.T,hT.le,le_rfl⟩)
      (fun ω=>min t (τ ω)) (by
        simpa only [WithTop.coe_min] using (isStoppingTime_const ℱ t).min hτ)
    simpa only [he] using hh.1
  have hAs:StronglyAdapted ℱ (fun t ω=>A (min t (σ ω)) ω) := by
    have hh:=hAa.stoppedProcess hAc hσ
    convert hh using 1
    funext t ω
    unfold stoppedProcess
    rw [←WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  have hQs:Martingale (fun t ω=>(M (min t (σ ω)) ω)^2-A (min t (σ ω)) ω) ℱ μ := by
    apply hB.driver_compensator.congr (fun t=>(hB.driver_martingale.stronglyAdapted t).pow 2 |>.sub (hAs t))
    intro t
    filter_upwards [hAe] with ω hω
    rw [d.stoppedBracketDensity_primitive,←hω]
    rfl
  have hQt:=d.continuous_martingale_stopped hT μ ℱ _ hQs
    (fun ω=>(((hMc ω).comp (continuous_id.min continuous_const)).pow 2).sub
      ((hAc ω).comp (continuous_id.min continuous_const))) τ hτ
  simp only [he] at hQt
  let Q:=fun t ω=>(M (min t (τ ω)) ω)^2-d.bracketDensityPrimitive (d.stoppedBracketDensity θ τ) t ω
  have hQe (t:Icc (0:ℝ) d.T):(fun ω=>(M (min t (τ ω)) ω)^2-A (min t (τ ω)) ω)=ᵐ[μ]Q t := by
    filter_upwards [hAe] with ω hω
    dsimp only [Q]
    rw [d.stoppedBracketDensity_primitive,hω]
  have hQm (t:Icc (0:ℝ) d.T):Measurable (Q t) :=
    (((hMt.stronglyAdapted t).mono (ℱ.le t)).measurable.pow_const 2).sub
      (hθτm.stronglyMeasurable.integral_prod_left').measurable
  have hQa:StronglyAdapted ℱ Q := by
    have hh:=stronglyAdapted_relativeCompleted_of_ae μ ℱ Q hQm
      (fun t=>(hQt.stronglyAdapted t).aestronglyMeasurable.congr (hQe t))
    rwa [hcomplete] at hh
  have hQ:Martingale Q ℱ μ:=hQt.congr hQa hQe
  obtain ⟨C,hCm,hCM,hCI,hCQ,-⟩:=d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    hT μ ℱ _ hMt (d.stoppedBracketDensity θ τ) hθτm hθτi
    (ae_of_all _ (fun w=>hθτn _ _)) hQ hM2
    (ae_of_all _ (fun ω=>(hMc ω).comp (continuous_id.min continuous_const))) U hU hEτ
  rw [hcomplete] at hCM hCI hCQ
  exact ⟨C,⟨hMt,hM2,hθτi,hQ,hCm,hCM,hCI,hCQ⟩⟩

end OriginalLSVCoefficientValues
end
end LSV
