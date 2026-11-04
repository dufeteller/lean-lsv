import LSV.LocalizedInverseContinuousGluing

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A continuous local stochastic integral against a unit-clock conductor.
Its finite stopped integrals are genuine completions of adapted elementary
sums. The stopping sequence and its exhaustion are part of the certificate,
not a convergence assumption about an unknown global integral. -/
def IsContinuousLocalUnitClockItoIntegral
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (W:Icc (0:ℝ) d.T→Ω→ℝ) (F:ℝ→Ω→ℝ) (I:Ω→C(Icc (0:ℝ) d.T,ℝ)) : Prop :=
  ∃σ:ℕ→Ω→Icc (0:ℝ) d.T,
    (∀n,IsStoppingTime ℱ (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T)))) ∧
    (∀ᵐω∂μ,Monotone (σ · ω)) ∧
    (∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T) ∧
    d.LocalBracketIntegralOnStops hT μ ℱ W F (fun _ _=>1) σ I

variable {d:OriginalLSVCoefficientValues} {hT:0≤d.T}
  {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
  {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}
  {W:Icc (0:ℝ) d.T→Ω→ℝ} {F:ℝ→Ω→ℝ} {I:Ω→C(Icc (0:ℝ) d.T,ℝ)}

theorem IsContinuousLocalUnitClockItoIntegral.measurable
    (h:d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W F I) : Measurable I := by
  obtain ⟨σ,-,-,-,hi⟩:=h
  exact hi.measurable_integral

theorem IsContinuousLocalUnitClockItoIntegral.stronglyAdapted
    (h:d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W F I) :
    StronglyAdapted ℱ (fun t ω=>I ω t) := by
  obtain ⟨σ,-,-,-,hi⟩:=h
  exact hi.integral_adapted

theorem IsContinuousLocalUnitClockItoIntegral.initial_zero [Fact ((0:ℝ)≤d.T)]
    (h:d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W F I) :
    ∀ᵐω∂μ,I ω ⊥=0 := by
  obtain ⟨σ,-,-,-,hi⟩:=h
  exact hi.initial_zero

/-- The actual stopped-integral certificate implies the standard local
martingale predicate for the global continuous integral. -/
theorem IsContinuousLocalUnitClockItoIntegral.locally [Fact ((0:ℝ)≤d.T)]
    (h:d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W F I) :
    ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ (fun t ω=>I ω t) μ := by
  obtain ⟨σ,hσ,hm,he,hi⟩:=h
  exact d.locally_martingale_of_compact_stops hT μ ℱ _ hi.initial_zero σ hσ hm he hi.integral_martingale

end OriginalLSVCoefficientValues
end
end LSV
