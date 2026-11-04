import LSV.LocalizedStoppingGrids

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Optional expectation on the compact time interval. The stopping time is
approximated from above by actual finite grids. The domination hypothesis is
explicit; for the stochastic integrals it follows from the proved maximal
energy estimate. Neither right-continuity nor completeness of the filtration
is assumed. -/
theorem continuous_martingale_optional_expectation
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0:ℝ) d.T→Ω→ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ω,Continuous (M · ω))
    (R : Ω→ℝ) (hR : Integrable R μ) (hb : ∀ᵐω∂μ,∀t,‖M t ω‖≤R ω)
    (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T)))) :
    Integrable (fun ω=>M (τ ω) ω) μ ∧
      (∫ω,M (τ ω) ω ∂μ)=∫ω,M ⟨d.T,hT.le,le_rfl⟩ ω ∂μ := by
  letI : Nonempty (Icc (0:ℝ) d.T):=⟨⟨0,le_rfl,hT.le⟩⟩
  have hm (σ : Ω→Icc (0:ℝ) d.T)
      (hs : IsStoppingTime ℱ (fun ω=>(σ ω:WithTop (Icc (0:ℝ) d.T)))) :
      Measurable (fun ω=>M (σ ω) ω) := by
    have hh : Measurable (stoppedValue M (fun ω=>(σ ω:WithTop (Icc (0:ℝ) d.T)))) := (measurable_stoppedValue (hM.stronglyAdapted.isStronglyProgressive_of_continuous hc) hs).mono hs.measurableSpace_le le_rfl
    have heval : stoppedValue M (fun ω=>(σ ω:WithTop (Icc (0:ℝ) d.T)))=(fun ω=>M (σ ω) ω) := by
      funext ω
      unfold stoppedValue
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    rw [heval] at hh
    exact hh
  have hi : Integrable (fun ω=>M (τ ω) ω) μ :=
    hR.mono' (hm τ hτ).aestronglyMeasurable (hb.mono (fun ω hω=>hω _))
  have he (n : ℕ) : (∫ω,M (d.stoppingGridUpper hT τ n ω) ω ∂μ)=
      ∫ω,M ⟨d.T,hT.le,le_rfl⟩ ω ∂μ := by
    have hs:=d.stoppingGridUpper_isStoppingTime hT ℱ τ hτ n
    have ht (ω : Ω) : (d.stoppingGridUpper hT τ n ω:WithTop (Icc (0:ℝ) d.T))≤
        (⟨d.T,hT.le,le_rfl⟩:Icc (0:ℝ) d.T):=WithTop.coe_le_coe.mpr (d.stoppingGridUpper hT τ n ω).2.2
    have hae:=hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hs ht
      (d.stoppingGridUpper_countable_range hT τ n)
    have hh:=integral_congr_ae hae
    rw [integral_condExp hs.measurableSpace_le] at hh
    simpa only [stoppedValue,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using hh
  have hl:=tendsto_integral_of_dominated_convergence R
    (fun n=>(hm _ (d.stoppingGridUpper_isStoppingTime hT ℱ τ hτ n)).aestronglyMeasurable)
    hR (fun n=>hb.mono (fun ω hω=>hω _))
    (ae_of_all _ (fun ω=>(hc ω).continuousAt.tendsto.comp (d.stoppingGridUpper_tendsto hT τ ω)))
  refine ⟨hi,?_⟩
  exact (tendsto_nhds_unique hl (by simpa only [he] using tendsto_const_nhds))

/-- The same stopping identity needs continuity only almost surely. The
continuous version and the relative augmentation are constructed explicitly. -/
theorem ae_continuous_martingale_optional_expectation
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0:ℝ) d.T→Ω→ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ᵐω∂μ,Continuous (M · ω))
    (R : Ω→ℝ) (hR : Integrable R μ) (hb : ∀ᵐω∂μ,∀t,‖M t ω‖≤R ω)
    (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T)))) :
    Integrable (fun ω=>M (τ ω) ω) μ ∧
      (∫ω,M (τ ω) ω ∂μ)=∫ω,M ⟨d.T,hT.le,le_rfl⟩ ω ∂μ := by
  obtain ⟨B,hBm,hBe⟩:=exists_measurable_continuous_path_version μ d.T M
    (fun t=>((hM.stronglyAdapted t).mono (ℱ.le t)).measurable) hc
  have he (t) : M t=ᵐ[μ](fun ω=>B ω t):=hBe.mono (fun ω hω=>(hω t).symm)
  have hBa : StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) := by
    apply stronglyAdapted_relativeCompleted_of_ae μ ℱ _ (fun t=>(ContinuousMap.measurable_eval t).comp hBm)
    exact fun t=>(hM.stronglyAdapted t).aestronglyMeasurable.congr (he t)
  have hBM := (martingale_relativeCompleted μ ℱ M hM).congr hBa he
  have hBb : ∀ᵐω∂μ,∀t,‖B ω t‖≤R ω := by
    filter_upwards [hb,hBe] with ω hω heω
    simpa only [heω] using hω
  have hτc : IsStoppingTime (relativeCompletedFiltration μ ℱ)
      (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))) :=
    fun t=>le_relativeCompletedFiltration μ ℱ t _ (hτ t)
  obtain ⟨hi,hiEq⟩:=d.continuous_martingale_optional_expectation hT μ _ _ hBM
    (fun ω=>(B ω).continuous) R hR hBb τ hτc
  have heτ : (fun ω=>B ω (τ ω))=ᵐ[μ](fun ω=>M (τ ω) ω):=hBe.mono (fun ω hω=>hω (τ ω))
  exact ⟨hi.congr heτ,(integral_congr_ae heτ).symm.trans
    (hiEq.trans (integral_congr_ae (he _).symm))⟩

end OriginalLSVCoefficientValues
end
end LSV
