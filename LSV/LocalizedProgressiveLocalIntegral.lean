import LSV.LocalizedContinuousGluing

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The actual elementary sums, and hence their completion, are unchanged
when the driver is replaced by an indistinguishable version. -/
theorem IsUniformGridItoIntegral.congr_driver
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W V : Icc (0:ℝ) d.T→Ω→ℝ} {F : ℝ→Ω→ℝ} {J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsUniformGridItoIntegral hT μ ℱ W F J)
    (he : ∀ᵐω∂μ,∀t,W t ω=V t ω) :
    d.IsUniformGridItoIntegral hT μ ℱ V F J := by
  obtain ⟨H,C,hC,hHa,hHb,hE,hL⟩:=hJ.approximation
  refine ⟨hJ.integrand_measurable,hJ.integrand_bounded,hJ.integral_memLp,H,C,hC,hHa,hHb,hE,?_⟩
  intro t
  have hid (n : ℕ) : (∫ω,(elementaryMartingaleProcess V (d.scalarNormalizationGrid hT n) (H n) (n+1) t ω-J t ω)^2 ∂μ)=
      ∫ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n) (H n) (n+1) t ω-J t ω)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with ω hω
    simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,hω]
  simpa only [hid] using hL t

theorem IsFiniteEnergyItoIntegral.congr_driver
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W V : Icc (0:ℝ) d.T→Ω→ℝ} {F : ℝ→Ω→ℝ} {J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT μ ℱ W F J)
    (he : ∀ᵐω∂μ,∀t,W t ω=V t ω) :
    d.IsFiniteEnergyItoIntegral hT μ ℱ V F J := by
  obtain ⟨Fn,Jn,hJn,hJa,hE,hL⟩:=hJ.approximation
  exact ⟨hJ.integrand_measurable,hJ.integrand_memLp,hJ.integral_memLp,
    Fn,Jn,fun n=>(hJn n).congr_driver he,hJa,hE,hL⟩

/-- Local stochastic integration for an almost surely continuous driver with
quadratic compensator t, under only pathwise finite energy of the progressive
integrand. Continuous versions, finite-energy stopped integrals and the
localizing sequence are all constructed on the original probability space.
There is no expectation bound on the unstopped energy, no completeness or
right-continuity assumption on the original filtration, and no assumption of
continuity of an unknown integral. This is not a superposition theorem and
does not yet treat general variable quadratic compensators. -/
theorem progressive_exists_local_integral_ae_continuous_driver
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T→Ω→ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (hWc : ∀ᵐω∂μ,Continuous (W · ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (hpath : ∀ᵐω∂μ,IntegrableOn (fun s=>(d.progressiveRealExtension hT.le U s ω)^2) (Ioc 0 d.T)) :
    ∃B : Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable B ∧
      StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) ∧
      ∃τ : ℕ→Ω→Icc (0:ℝ) d.T,
        (∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
          (fun ω=>(τ n ω:WithTop (Icc (0:ℝ) d.T)))) ∧
        (∀ω,Monotone (τ · ω)) ∧ (∀ω,∃N:ℕ,∀n≥N,(τ n ω).1=d.T) ∧
        ∀n,Martingale (fun t ω=>B ω (min t (τ n ω))) (relativeCompletedFiltration μ ℱ) μ ∧
          d.IsFiniteEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
            (d.progressiveRealExtension hT.le (stoppedIntegrand U (τ n)))
            (fun t ω=>B ω (min t (τ n ω))) := by
  obtain ⟨V,hVm,hVe⟩:=exists_measurable_continuous_path_version μ d.T W
    (fun t=>((hW.stronglyAdapted t).mono (ℱ.le t)).measurable) hWc
  have he (t) : W t=ᵐ[μ](fun ω=>V ω t):=hVe.mono (fun ω hω=>(hω t).symm)
  have hVa : StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>V ω t) := by
    apply stronglyAdapted_relativeCompleted_of_ae μ ℱ _ (fun t=>(ContinuousMap.measurable_eval t).comp hVm)
    exact fun t=>(hW.stronglyAdapted t).aestronglyMeasurable.congr (he t)
  have hVM := (martingale_relativeCompleted μ ℱ W hW).congr hVa he
  have hVQ : Martingale (fun t ω=>(V ω t)^2-t.1) (relativeCompletedFiltration μ ℱ) μ := by
    apply (martingale_relativeCompleted μ ℱ _ hQ).congr (fun t=>(hVa t).pow 2 |>.sub stronglyMeasurable_const)
    intro t
    exact (he t).mono (fun ω hω=>by change (W t ω)^2-t.1=(V ω t)^2-t.1; rw [hω])
  have hV2 (t) : MemLp (fun ω=>V ω t) 2 μ:=(hW2 t).ae_eq (he t)
  have hUc : IsStronglyProgressive (relativeCompletedFiltration μ ℱ) U := by
    intro t
    exact (hU t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  obtain ⟨B,hBm,hBa,τ,hτ,hτmono,hτend,hBI⟩:=d.progressive_exists_continuous_local_integral hT μ
    (relativeCompletedFiltration μ ℱ) (fun t ω=>V ω t) hVM hVQ hV2 (fun ω=>(V ω).continuous) U hUc hpath
  simp only [relativeCompletedFiltration_idempotent] at hBa hτ hBI
  exact ⟨B,hBm,hBa,τ,hτ,hτmono,hτend,fun n=>⟨(hBI n).1,(hBI n).2.congr_driver hVe⟩⟩

end OriginalLSVCoefficientValues
end
end LSV
