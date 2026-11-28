import LSV.LocalizedContinuousMartingaleStopping

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Stop an almost-surely continuous martingale without imposing pathwise
regularity on exceptional paths. Ambient measurability of the stopped values
suffices; the relative completed filtration is constructed, not assumed. -/
theorem ae_continuous_martingale_stopped
    (d:OriginalLSVCoefficientValues) (hT:0<d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀ᵐu∂μ,Continuous (M · u)) (τ:Ω→Icc (0:ℝ) d.T)
    (hτ:IsStoppingTime ℱ (fun u=>(τ u:WithTop (Icc (0:ℝ) d.T))))
    (hm:∀t:Icc (0:ℝ) d.T,Measurable (fun u=>M (min t (τ u)) u)) :
    Martingale (fun t u=>M (min t (τ u)) u) (relativeCompletedFiltration μ ℱ) μ := by
  letI : Nonempty (Icc (0:ℝ) d.T) := ⟨⟨0,le_rfl,hT.le⟩⟩
  obtain ⟨B,hBm,hBe⟩ := exists_measurable_continuous_path_version μ d.T M
    (fun t=>((hM.stronglyAdapted t).mono (ℱ.le t)).measurable) hc
  have he (t) : M t=ᵐ[μ](fun u=>B u t) := hBe.mono (fun u hu=>(hu t).symm)
  have hBa : StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t u=>B u t) :=
    stronglyAdapted_relativeCompleted_of_ae μ ℱ _
      (fun t=>(ContinuousMap.measurable_eval t).comp hBm)
      (fun t=>(hM.stronglyAdapted t).aestronglyMeasurable.congr (he t))
  have hBM := (martingale_relativeCompleted μ ℱ M hM).congr hBa he
  have hτc : IsStoppingTime (relativeCompletedFiltration μ ℱ)
      (fun u=>(τ u:WithTop (Icc (0:ℝ) d.T))) :=
    fun t=>le_relativeCompletedFiltration μ ℱ t _ (hτ t)
  have hS := d.continuous_martingale_stopped hT μ _ _ hBM (fun u=>(B u).continuous) τ hτc
  have hs (t:Icc (0:ℝ) d.T) : (fun u=>B u (min t (τ u)))=ᵐ[μ]
      (fun u=>M (min t (τ u)) u) := hBe.mono (fun u hu=>hu _)
  have hSa : StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t u=>M (min t (τ u)) u) := by
    intro t
    apply Measurable.stronglyMeasurable
    intro A hA
    obtain ⟨_,V,hV,hEq⟩ := (hS.stronglyAdapted t).measurable hA
    refine ⟨hm t hA,V,hV,?_⟩
    apply Filter.EventuallyEq.trans _ hEq
    filter_upwards [hs t] with u hu
    simp only [mem_preimage,hu]
  exact hS.congr hSa hs

/-- A Borel target indistinguishable from the stopped martingale inherits
its martingale property in the same relative completion. This avoids any
assumption about measurability of a particular exceptional-path stopped value. -/
theorem ae_continuous_martingale_stopped_target
    (d:OriginalLSVCoefficientValues) (hT:0<d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀ᵐu∂μ,Continuous (M · u)) (τ:Ω→Icc (0:ℝ) d.T)
    (hτ:IsStoppingTime ℱ (fun u=>(τ u:WithTop (Icc (0:ℝ) d.T))))
    (Y:Icc (0:ℝ) d.T→Ω→ℝ) (hY:∀t,Measurable (Y t))
    (he:∀ᵐu∂μ,∀t,Y t u=M (min t (τ u)) u) :
    Martingale Y (relativeCompletedFiltration μ ℱ) μ := by
  obtain ⟨B,hBm,hBe⟩:=exists_measurable_continuous_path_version μ d.T M
    (fun t=>((hM.stronglyAdapted t).mono (ℱ.le t)).measurable) hc
  have hBa:StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t u=>B u t) :=
    stronglyAdapted_relativeCompleted_of_ae μ ℱ _
      (fun t=>(ContinuousMap.measurable_eval t).comp hBm)
      (fun t=>(hM.stronglyAdapted t).aestronglyMeasurable.congr (hBe.mono (fun u hu=>(hu t).symm)))
  have hBM:=(martingale_relativeCompleted μ ℱ M hM).congr hBa
    (fun t=>hBe.mono (fun u hu=>(hu t).symm))
  have hτc:IsStoppingTime (relativeCompletedFiltration μ ℱ)
      (fun u=>(τ u:WithTop (Icc (0:ℝ) d.T))) :=
    fun t=>le_relativeCompletedFiltration μ ℱ t _ (hτ t)
  have hS:=d.continuous_martingale_stopped hT μ _ _ hBM (fun u=>(B u).continuous) τ hτc
  have hs (t:Icc (0:ℝ) d.T):(fun u=>B u (min t (τ u)))=ᵐ[μ]Y t := by
    filter_upwards [hBe,he] with u hu hy
    exact (hu _).trans (hy t).symm
  have hYa:StronglyAdapted (relativeCompletedFiltration μ ℱ) Y := by
    intro t
    apply Measurable.stronglyMeasurable
    intro A hA
    obtain ⟨_,V,hV,hEq⟩:=(hS.stronglyAdapted t).measurable hA
    refine ⟨hY t hA,V,hV,?_⟩
    apply Filter.EventuallyEq.trans _ hEq
    filter_upwards [hs t] with u hu
    simp only [mem_preimage,hu]
  exact hS.congr hYa hs

end OriginalLSVCoefficientValues
end
end LSV
