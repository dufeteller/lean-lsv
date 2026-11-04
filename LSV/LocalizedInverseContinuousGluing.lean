import LSV.LocalizedNormalizedDriverCertificates

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The inverse finite integrals glue to one measurable adapted continuous
integral on the entire horizon. The limit agrees with the same original
conductor simultaneously at every time. No convergence is supplied as an
input: the common stopping sequence is almost surely eventually terminal. -/
theorem PositiveLocalBracketDriver.inverse_integrals_glue
    {d:OriginalLSVCoefficientValues} {hT:0<d.T} [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}
    (L:d.PositiveLocalBracketDriver hT μ ℱ)
    (σ:ℕ→Ω→Icc (0:ℝ) d.T) (W:Ω→C(Icc (0:ℝ) d.T,ℝ))
    (hσ:∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
      (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T))))
    (hm:∀ᵐω∂μ,Monotone (σ · ω))
    (he:∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T)
    (hW:d.LocalBracketIntegralOnStops hT.le μ (relativeCompletedFiltration μ ℱ) L.driver
      (d.progressiveRealExtension hT.le L.normalizingIntegrand)
      (d.progressiveRealExtension hT.le L.density) σ W)
    (hclock:∀n,Martingale (fun t ω=>(W ω (min t (σ n ω)))^2-(min t (σ n ω)).1)
      (relativeCompletedFiltration μ ℱ) μ)
    (hD:d.FiniteBracketDriverOnStops hT.le μ (relativeCompletedFiltration μ ℱ) L.driver
      (d.progressiveRealExtension hT.le L.density) σ) :
    ∃I:Ω→C(Icc (0:ℝ) d.T,ℝ),
      d.LocalBracketIntegralOnStops hT.le μ (relativeCompletedFiltration μ ℱ) (fun t ω=>W ω t)
        (d.progressiveRealExtension hT.le (fun t ω=>Real.sqrt (L.density t ω)))
        (fun _ _=>1) σ I ∧ (∀ᵐω∂μ,∀t,I ω t=L.driver t ω) := by
  let 𝒢:=relativeCompletedFiltration μ ℱ
  let V:=fun t ω=>Real.sqrt (L.density t ω)
  let Jn:=fun n ω=>(⟨fun t=>L.driver (min t (σ n ω)) ω,
    (L.driver_continuous ω).comp (continuous_id.min continuous_const)⟩:C(Icc (0:ℝ) d.T,ℝ))
  have hV:IsStronglyProgressive 𝒢 V:=fun t=>
    ((L.density_progressive t).measurable.sqrt.stronglyMeasurable).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hi:=L.inverse_integral_on_stops σ W hσ hW hD
  have hpieces (n):d.LocalizedBracketIntegralPiece hT.le μ 𝒢 (fun t ω=>W ω t)
      (d.progressiveRealExtension hT.le V) (fun _ _=>1) (σ n) (Jn n) := by
    have hunit (t:Icc (0:ℝ) d.T) (ω:Ω):
        d.bracketDensityPrimitive (d.stoppedBracketDensity (fun _ _=>1) (σ n)) t ω=(min t (σ n ω)).1 := by
      rw [d.stoppedBracketDensity_primitive]
      simp [bracketDensityPrimitive,t.2.1,(σ n ω).2.1]
    have hvθ (s:ℝ) (ω:Ω):(d.progressiveRealExtension hT.le V s ω)^2*
        d.stoppedBracketDensity (fun _ _=>1) (σ n) s ω=
        d.stoppedBracketDensity (d.progressiveRealExtension hT.le L.density) (σ n) s ω := by
      by_cases hs:s∈Iic (σ n ω).1
      · simp only [stoppedBracketDensity,indicator_of_mem hs,mul_one,progressiveRealExtension,V]
        exact Real.sq_sqrt (L.density_positive _ _).le
      · simp only [stoppedBracketDensity,indicator_of_notMem hs,mul_zero]
    refine ⟨hW.integral_martingale n,(hW.integral_property n).integral_memLp,?_,?_,?_,
      hD.driver_martingale n,hi n,?_⟩
    · apply d.stoppedBracketDensity_integrable_of_energy_bound μ (fun _ _=>1) measurable_const
        (ae_of_all _ (fun _=>by norm_num))
        (ae_of_all _ (fun _=>integrableOn_const (by simp [Real.volume_Ioc]))) (σ n)
        (d.finite_stoppingTime_measurable 𝒢 (σ n) (hσ n)) d.T
      apply ae_of_all
      intro ω
      simpa [bracketDensityPrimitive,(σ n ω).2.1] using (σ n ω).2.2
    · simpa only [hunit] using hclock n
    · apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      exact (((hD.driver_martingale n).stronglyAdapted t).mono (𝒢.le t)).measurable
    · simpa only [hvθ,bracketDensityPrimitive,Jn,ContinuousMap.coe_mk] using hD.driver_compensator n
  obtain ⟨I,hI,hIe⟩:=d.prepared_integral_pieces_glue hT μ 𝒢
    (relativeCompletedFiltration_idempotent μ ℱ) (fun t ω=>W ω t) V (fun _ _=>1)
    (fun ω=>(W ω).continuous) hV measurable_const (fun _ _=>by norm_num) σ hσ hm he Jn hpieces
  refine ⟨I,hI,?_⟩
  filter_upwards [hIe,he] with ω hω heω
  obtain ⟨N,hN⟩:=heω
  intro t
  have ht:t≤σ N ω:=by change t.1≤(σ N ω).1;rw [hN N le_rfl];exact t.2.2
  have hh:=hω N t
  simpa only [min_eq_left ht,Jn,ContinuousMap.coe_mk] using hh

end OriginalLSVCoefficientValues
end
end LSV
