import LSV.LocalizedIntegralInverseFinite
import LSV.LocalizedVectorDriverCertificates
import LSV.LocalizedNormalizedPair

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The same original continuous conductor is the local integral of its
square-root density against the constructed normalized conductor. Every
finite stopped integral is an actual energy-limit integral. -/
def LocalBracketInverseOnStops
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (L:d.PositiveLocalBracketDriver hT μ ℱ)
    (σ:ℕ→Ω→Icc (0:ℝ) d.T) (W:Ω→C(Icc (0:ℝ) d.T,ℝ)) : Prop :=
  ∀n,d.IsFiniteBracketEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ)
    (fun t ω=>W ω (min t (σ n ω))) (d.stoppedBracketDensity (fun _ _=>1) (σ n))
    (d.progressiveRealExtension hT.le (fun t ω=>Real.sqrt (L.density t ω)))
    (fun t ω=>L.driver (min t (σ n ω)) ω)

/-- The reciprocal-root construction can be inverted on its actual localizers,
using only the retained original-driver facts. In particular no lower bound
on the density, inverse moment, or inverse-integral existence is assumed. -/
theorem PositiveLocalBracketDriver.inverse_integral_on_stops
    {d:OriginalLSVCoefficientValues} {hT:0<d.T} [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}
    (L:d.PositiveLocalBracketDriver hT μ ℱ)
    (σ:ℕ→Ω→Icc (0:ℝ) d.T) (W:Ω→C(Icc (0:ℝ) d.T,ℝ))
    (hσ:∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
      (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T))))
    (hW:d.LocalBracketIntegralOnStops hT.le μ (relativeCompletedFiltration μ ℱ) L.driver
      (d.progressiveRealExtension hT.le L.normalizingIntegrand)
      (d.progressiveRealExtension hT.le L.density) σ W)
    (hD:d.FiniteBracketDriverOnStops hT.le μ (relativeCompletedFiltration μ ℱ) L.driver
      (d.progressiveRealExtension hT.le L.density) σ) :
    d.LocalBracketInverseOnStops hT μ ℱ L σ W := by
  let 𝒢:=relativeCompletedFiltration μ ℱ
  let θ:=d.progressiveRealExtension hT.le L.density
  have hθm:=d.progressiveRealExtension_measurable hT.le ℱ L.density L.density_progressive
  have hU:IsStronglyProgressive 𝒢 L.normalizingIntegrand:=fun t=>
    (L.normalizingIntegrand_progressive t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hV:IsStronglyProgressive 𝒢 (fun t ω=>Real.sqrt (L.density t ω)):=fun t=>
    ((L.density_progressive t).measurable.sqrt.stronglyMeasurable).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  intro n
  have hθsm:=d.stoppedBracketDensity_measurable θ hθm (σ n)
    (d.finite_stoppingTime_measurable 𝒢 (σ n) (hσ n))
  have hθsn (s:ℝ) (ω:Ω):0≤d.stoppedBracketDensity θ (σ n) s ω:=
    indicator_nonneg (fun _ _=>(L.density_positive _ _).le) _
  have hη:(fun s ω=>(d.progressiveRealExtension hT.le L.normalizingIntegrand s ω)^2*
      d.stoppedBracketDensity θ (σ n) s ω)=d.stoppedBracketDensity (fun _ _=>1) (σ n) := by
    funext s ω
    by_cases hs:s≤(σ n ω).1
    · simpa only [stoppedBracketDensity,mem_Iic,hs,indicator_of_mem] using L.normalizing_energy s ω
    · have hh:s∉Iic (σ n ω).1:=hs
      simp only [stoppedBracketDensity,indicator_of_notMem hh,mul_zero]
  have hh:=d.finiteBracketIntegral_inverse hT μ 𝒢
    (fun t ω=>L.driver (min t (σ n ω)) ω) (fun t ω=>W ω (min t (σ n ω)))
    (d.stoppedBracketDensity θ (σ n)) (hD.driver_martingale n) (hW.integral_martingale n)
    (fun ω=>(L.driver_continuous ω).comp (continuous_id.min continuous_const))
    (fun ω=>(W ω).continuous.comp (continuous_id.min continuous_const))
    (ae_of_all _ (fun ω=>by
      simp only [min_eq_left bot_le,Pi.zero_apply]
      rw [show (⊥:Icc (0:ℝ) d.T)=⟨0,le_rfl,hT.le⟩ from Subtype.ext (Icc.coe_bot _ _)]
      exact L.driver_zero ω))
    (hD.driver_memLp n) hθsm (hD.density_integrable n) (ae_of_all _ (fun _=>hθsn _ _))
    (hD.driver_compensator n) L.normalizingIntegrand (fun t ω=>Real.sqrt (L.density t ω)) hU hV
    (fun t ω=>inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (L.density_positive t ω))))
    (hW.integral_property n)
  rw [show relativeCompletedFiltration μ 𝒢=𝒢 from relativeCompletedFiltration_idempotent μ ℱ,hη] at hh
  exact hh

end OriginalLSVCoefficientValues
end
end LSV
