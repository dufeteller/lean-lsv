import LSV.LocalizedCompactCertificate
import LSV.LocalizedBoundedUnitClockStops
import LSV.LocalizedOptionalExpectation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A zero-started, adapted local martingale with almost-surely continuous
paths has a single continuous, everywhere zero-started local-martingale
version in the constructed relative completion. No square compensator is used. -/
theorem local_martingale_exists_regular_continuous_version
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (ha:StronglyAdapted ℱ M)
    (hM:ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ M μ)
    (hc:∀ᵐu∂μ,Continuous (M · u)) (h0:∀u,M ⊥ u=0) :
    ∃V:Icc (0:ℝ) d.T→Ω→ℝ,
      StronglyAdapted (relativeCompletedFiltration μ ℱ) V ∧
      (∀u,Continuous (V · u)) ∧ (∀u,V ⊥ u=0) ∧
      (∀ᵐu∂μ,∀t,V t u=M t u) ∧
      ProbabilityTheory.Locally (fun X=>Martingale X (relativeCompletedFiltration μ ℱ) μ)
        (relativeCompletedFiltration μ ℱ) V μ := by
  obtain ⟨B,hBm,hBe⟩:=exists_measurable_continuous_path_version μ d.T M
    (fun t=>((ha t).mono (ℱ.le t)).measurable) hc
  let W:=fun t u=>B u t
  have hWa:StronglyAdapted (relativeCompletedFiltration μ ℱ) W :=
    stronglyAdapted_relativeCompleted_of_ae μ ℱ W
      (fun t=>(ContinuousMap.measurable_eval t).comp hBm)
      (fun t=>(ha t).aestronglyMeasurable.congr (hBe.mono (fun u hu=>(hu t).symm)))
  have hW0:∀ᵐu∂μ,W ⊥ u=0 := hBe.mono (fun u hu=>(hu ⊥).trans (h0 u))
  let V:=initialZeroVersion W
  have hVa:=initialZeroVersion_adapted (relativeCompletedFiltration μ ℱ) W hWa
  have hVc:∀u,Continuous (V · u) := initialZeroVersion_continuous W (fun u=>(B u).continuous)
  have hV0:∀u,V ⊥ u=0 := initialZeroVersion_initial W
  have hVe:∀ᵐu∂μ,∀t,V t u=M t u := by
    filter_upwards [initialZeroVersion_ae_eq μ W hW0,hBe] with u hu hv
    exact fun t=>(hu t).trans (hv t)
  obtain ⟨σ,hσ,hm,he,hS⟩:=locally_martingale_exists_compact_stops μ ℱ M h0 hM
  have hσc (n:ℕ):IsStoppingTime (relativeCompletedFiltration μ ℱ)
      (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T))) :=
    fun t=>le_relativeCompletedFiltration μ ℱ t _ (hσ n t)
  refine ⟨V,hVa,hVc,hV0,hVe,?_⟩
  apply d.locally_martingale_of_compact_stops hT.le μ (relativeCompletedFiltration μ ℱ)
    V (ae_of_all _ hV0) σ hσc hm
      (he.mono (fun u hu=>by
        obtain ⟨N,hN⟩:=hu
        exact ⟨N,fun n hn=>congrArg Subtype.val (hN n hn)⟩))
  intro n
  have hVs:StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t u=>V (min t (σ n u)) u) := by
    have hh:=hVa.stoppedProcess hVc (hσc n)
    convert hh using 1
    funext t u
    unfold stoppedProcess
    rw [←WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  exact (martingale_relativeCompleted μ ℱ _ (hS n)).congr hVs
    (fun t=>hVe.mono (fun u hu=>(hu _).symm))

end OriginalLSVCoefficientValues
end
end LSV
