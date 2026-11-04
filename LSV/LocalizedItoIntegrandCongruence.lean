import LSV.LocalizedGlobalItoIntegral

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Replacing an integrand on a common time-null set preserves the actual
finite-energy completion, not just a formal stochastic-integral notation. -/
theorem IsFiniteBracketEnergyItoIntegral.congr_integrand_time_ae
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {θ F G : ℝ→Ω→ℝ}
    {J : Icc (0:ℝ) d.T→Ω→ℝ}
    (h : d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ F J)
    (hG : Measurable (fun w:ℝ×Ω=>G w.1 w.2))
    (he : ∀ω,(fun s=>F s ω)=ᵐ[volume.restrict (Ioc 0 d.T)](fun s=>G s ω)) :
    d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ G J := by
  have hp : (fun w:Ω×ℝ=>F w.2 w.1)=ᵐ[μ.prod (volume.restrict (Ioc 0 d.T))]
      (fun w=>G w.2 w.1):=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (h.integrand_measurable.comp measurable_swap) (hG.comp measurable_swap))).mpr
        (ae_of_all _ he)
  have hw : (fun w:Ω×ℝ=>F w.2 w.1)=ᵐ[d.bracketEnergyMeasure μ θ]
      (fun w=>G w.2 w.1):=
    (withDensity_absolutelyContinuous _ _).ae_eq hp
  obtain ⟨Fn,Jn,hJn,hJa,hE,hI⟩:=h.approximation
  refine ⟨hG,h.integrand_memLp.ae_eq hw,h.integral_memLp,Fn,Jn,hJn,hJa,?_,hI⟩
  have heq (n : ℕ) : (∫w,(Fn n w.2 w.1-G w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ)=
      ∫w,(Fn n w.2 w.1-F w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ:=
    integral_congr_ae (hw.mono (fun _ h=>by dsimp only at h ⊢; rw [h]))
  simpa only [heq] using hE

theorem LocalBracketIntegralOnStops.congr_integrand_time_ae
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {θ F G : ℝ→Ω→ℝ}
    {σ : ℕ→Ω→Icc (0:ℝ) d.T} {J : Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (h : d.LocalBracketIntegralOnStops hT μ ℱ W F θ σ J)
    (hG : Measurable (fun w:ℝ×Ω=>G w.1 w.2))
    (he : ∀ω,(fun s=>F s ω)=ᵐ[volume.restrict (Ioc 0 d.T)](fun s=>G s ω)) :
    d.LocalBracketIntegralOnStops hT μ ℱ W G θ σ J := by
  refine ⟨h.measurable_integral,h.integral_adapted,h.integral_martingale,
    fun n=>(h.integral_property n).congr_integrand_time_ae hG he,?_⟩
  intro n
  have heq : (fun t ω=>(J ω (min t (σ n ω)))^2-
      ∫s in Ioc 0 t.1,(G s ω)^2*d.stoppedBracketDensity θ (σ n) s ω)=
      (fun t ω=>(J ω (min t (σ n ω)))^2-
      ∫s in Ioc 0 t.1,(F s ω)^2*d.stoppedBracketDensity θ (σ n) s ω):=by
    funext t ω
    congr 1
    apply integral_congr_ae
    exact (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl t.2.2)
      (he ω)).mono (fun _ hs=>by dsimp only at hs ⊢; rw [hs])
  rw [heq]
  exact h.integral_compensator n

/-- The same continuous local integral and the same localizing sequence
remain valid after changing the integrand only on time-null sections. -/
theorem IsContinuousLocalUnitClockItoIntegral.congr_integrand_time_ae
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F G : ℝ→Ω→ℝ}
    {J : Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (h : d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W F J)
    (hG : Measurable (fun w:ℝ×Ω=>G w.1 w.2))
    (he : ∀ω,(fun s=>F s ω)=ᵐ[volume.restrict (Ioc 0 d.T)](fun s=>G s ω)) :
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W G J := by
  obtain ⟨σ,hσ,hm,hend,hJ⟩:=h
  exact ⟨σ,hσ,hm,hend,hJ.congr_integrand_time_ae hG he⟩

end OriginalLSVCoefficientValues
end
end LSV
