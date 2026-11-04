import LSV.LocalizedBracketNormalization
import LSV.LocalizedCompactCertificate
import LSV.LocalizedIntegralInitialValue

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The same two original conductors, normalized by their actual positive
bracket densities. Both diagonal clocks and the original correlation are
identified on the constructed common localizers. -/
structure NormalizedLocalPairOnStops
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (L R:d.PositiveLocalBracketDriver hT μ ℱ) (ρ:Icc (0:ℝ) d.T→Ω→ℝ)
    (σ:ℕ→Ω→Icc (0:ℝ) d.T) (W B:Ω→C(Icc (0:ℝ) d.T,ℝ)) : Prop where
  left_integral : d.LocalBracketIntegralOnStops hT.le μ (relativeCompletedFiltration μ ℱ) L.driver
    (d.progressiveRealExtension hT.le L.normalizingIntegrand) (d.progressiveRealExtension hT.le L.density) σ W
  right_integral : d.LocalBracketIntegralOnStops hT.le μ (relativeCompletedFiltration μ ℱ) R.driver
    (d.progressiveRealExtension hT.le R.normalizingIntegrand) (d.progressiveRealExtension hT.le R.density) σ B
  left_clock : ∀n,Martingale (fun t ω=>(W ω (min t (σ n ω)))^2-(min t (σ n ω)).1)
    (relativeCompletedFiltration μ ℱ) μ
  right_clock : ∀n,Martingale (fun t ω=>(B ω (min t (σ n ω)))^2-(min t (σ n ω)).1)
    (relativeCompletedFiltration μ ℱ) μ
  correlation : ∀n,Martingale (fun t ω=>W ω (min t (σ n ω))*B ω (min t (σ n ω))-
    d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) (min t (σ n ω)) ω)
      (relativeCompletedFiltration μ ℱ) μ

/-- Genuine reciprocal-square-root normalization of local conductors.
Strict positivity is pointwise; no deterministic positive lower bound or
inverse-moment estimate is required. This gives the local martingale and
compensator hypotheses for a later Lévy characterization, not yet that
characterization itself. -/
theorem local_drivers_exists_normalized_pair
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (L R:d.PositiveLocalBracketDriver hT μ ℱ)
    (C ρ:Icc (0:ℝ) d.T→Ω→ℝ)
    (hCc:∀ω,Continuous (C · ω)) (hC0:∀ω,C ⟨0,le_rfl,hT.le⟩ ω=0)
    (hρ:IsStronglyProgressive ℱ ρ) (hρb:∀t ω,|ρ t ω|≤1)
    (hCe:∀ᵐω∂μ,∀t,C t ω=d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun u ω=>ρ u ω*Real.sqrt (L.density u ω)*Real.sqrt (R.density u ω))) t ω)
    (hC:ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ
      (fun t ω=>L.driver t ω*R.driver t ω-C t ω) μ) :
    ∃σ:ℕ→Ω→Icc (0:ℝ) d.T,
      (∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
        (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ᵐω∂μ,Monotone (σ · ω)) ∧
      (∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T) ∧
      ∃W B:Ω→C(Icc (0:ℝ) d.T,ℝ),d.NormalizedLocalPairOnStops hT μ ℱ L R ρ σ W B := by
  let c:=fun t ω=>ρ t ω*Real.sqrt (L.density t ω)*Real.sqrt (R.density t ω)
  have hc:IsStronglyProgressive ℱ c:=fun t=>
    ((hρ t).mul ((L.density_progressive t).measurable.sqrt.stronglyMeasurable)).mul
      ((R.density_progressive t).measurable.sqrt.stronglyMeasurable)
  obtain ⟨σ,hσ,hm,he,W,B,hW,hB,hWB⟩:=d.local_vector_exists_continuous_integrals hT μ ℱ
    L.normalizedInput R.normalizedInput C c hCc hC0 hc hCe hC
    (fun t ω=>correlation_bracket_density_psd _ _ _ (L.density_positive t ω).le
      (R.density_positive t ω).le (hρb t ω))
  refine ⟨σ,hσ,hm,he,W,B,⟨hW,hB,?_,?_,?_⟩⟩
  · intro n
    have hh:=hW.integral_compensator n
    change Martingale (fun t ω=>(W ω (min t (σ n ω)))^2-
      (∫s in Ioc 0 t.1,(d.progressiveRealExtension hT.le L.normalizingIntegrand s ω)^2*
        d.stoppedBracketDensity (d.progressiveRealExtension hT.le L.density) (σ n) s ω)) _ μ at hh
    simpa only [L.normalized_stopped_energy] using hh
  · intro n
    have hh:=hB.integral_compensator n
    change Martingale (fun t ω=>(B ω (min t (σ n ω)))^2-
      (∫s in Ioc 0 t.1,(d.progressiveRealExtension hT.le R.normalizingIntegrand s ω)^2*
        d.stoppedBracketDensity (d.progressiveRealExtension hT.le R.density) (σ n) s ω)) _ μ at hh
    simpa only [R.normalized_stopped_energy] using hh
  · intro n
    have hh:=hWB n
    change Martingale (fun t ω=>W ω (min t (σ n ω))*B ω (min t (σ n ω))-
      (∫s in Ioc 0 t.1,d.progressiveRealExtension hT.le L.normalizingIntegrand s ω*
        d.progressiveRealExtension hT.le R.normalizingIntegrand s ω*
        d.stoppedBracketDensity (d.progressiveRealExtension hT.le
          (fun u ω=>ρ u ω*Real.sqrt (L.density u ω)*Real.sqrt (R.density u ω))) (σ n) s ω)) _ μ at hh
    simpa only [L.normalized_stopped_cross_energy R ρ] using hh

/-- The explicit common stopping certificates imply the five standard
local-martingale statements for the same two normalized processes. -/
theorem NormalizedLocalPairOnStops.locally
    {d:OriginalLSVCoefficientValues} {hT:0<d.T} [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}
    {L R:d.PositiveLocalBracketDriver hT μ ℱ} {ρ:Icc (0:ℝ) d.T→Ω→ℝ}
    {σ:ℕ→Ω→Icc (0:ℝ) d.T} {W B:Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (h:d.NormalizedLocalPairOnStops hT μ ℱ L R ρ σ W B)
    (hσ:∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
      (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T))))
    (hm:∀ᵐω∂μ,Monotone (σ · ω))
    (he:∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T) :
    let 𝒢:=relativeCompletedFiltration μ ℱ
    ProbabilityTheory.Locally (fun X=>Martingale X 𝒢 μ) 𝒢 (fun t ω=>W ω t) μ ∧
    ProbabilityTheory.Locally (fun X=>Martingale X 𝒢 μ) 𝒢 (fun t ω=>B ω t) μ ∧
    ProbabilityTheory.Locally (fun X=>Martingale X 𝒢 μ) 𝒢 (fun t ω=>(W ω t)^2-t.1) μ ∧
    ProbabilityTheory.Locally (fun X=>Martingale X 𝒢 μ) 𝒢 (fun t ω=>(B ω t)^2-t.1) μ ∧
    ProbabilityTheory.Locally (fun X=>Martingale X 𝒢 μ) 𝒢 (fun t ω=>W ω t*B ω t-
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) t ω) μ := by
  let 𝒢:=relativeCompletedFiltration μ ℱ
  have hW0:=h.left_integral.initial_zero
  have hB0:=h.right_integral.initial_zero
  refine ⟨d.locally_martingale_of_compact_stops hT.le μ 𝒢 _ hW0 σ hσ hm he h.left_integral.integral_martingale,
    d.locally_martingale_of_compact_stops hT.le μ 𝒢 _ hB0 σ hσ hm he h.right_integral.integral_martingale,?_,?_,?_⟩
  · apply d.locally_martingale_of_compact_stops hT.le μ 𝒢 _ _ σ hσ hm he h.left_clock
    exact hW0.mono (fun _ h0=>by simp only [h0,Pi.zero_apply,zero_pow (by decide:2≠0),Icc.coe_bot,sub_zero])
  · apply d.locally_martingale_of_compact_stops hT.le μ 𝒢 _ _ σ hσ hm he h.right_clock
    exact hB0.mono (fun _ h0=>by simp only [h0,Pi.zero_apply,zero_pow (by decide:2≠0),Icc.coe_bot,sub_zero])
  · apply d.locally_martingale_of_compact_stops hT.le μ 𝒢 _ _ σ hσ hm he h.correlation
    filter_upwards [hW0,hB0] with ω h1 h2
    simp only [h1,h2,Pi.zero_apply,zero_mul,bracketDensityPrimitive,Icc.coe_bot,Ioc_self,Measure.restrict_empty,integral_zero_measure,sub_zero]

end OriginalLSVCoefficientValues
end
end LSV
