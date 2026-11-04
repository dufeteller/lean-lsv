import LSV.LocalizedLocalDriverPreparedPieces
import LSV.LocalizedFiniteBracketDriverCompatibility

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Stopping the bracket density stops the actual weighted primitive. This
identity is pointwise and does not assume integrability of the primitive. -/
theorem stoppedBracketDensity_weighted_primitive
    (d : OriginalLSVCoefficientValues) {Ω:Type*}
    (F θ : ℝ→Ω→ℝ) (σ : Ω→Icc (0:ℝ) d.T)
    (t:Icc (0:ℝ) d.T) (ω:Ω) :
    (∫s in Ioc 0 t.1,(F s ω)^2*d.stoppedBracketDensity θ σ s ω)=
      d.bracketDensityPrimitive (fun s ω=>(F s ω)^2*θ s ω) (min t (σ ω)) ω := by
  have he : (fun s=>(F s ω)^2*d.stoppedBracketDensity θ σ s ω)=
      (fun s=>d.stoppedBracketDensity (fun s ω=>(F s ω)^2*θ s ω) σ s ω) := by
    funext s
    classical
    by_cases hs:s∈Iic (σ ω).1
    · simp only [stoppedBracketDensity,indicator_of_mem hs]
    · simp only [stoppedBracketDensity,indicator_of_notMem hs,mul_zero]
  rw [he]
  exact d.stoppedBracketDensity_primitive _ σ t ω

/-- Actual finite pieces constructed at nested stopping times agree before
the smaller time. Their two stopped drivers and two bracket measures are
handled by the verified different-driver compatibility theorem. -/
theorem LocalizedBracketIntegralPiece.compatible
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {M U : Icc (0:ℝ) d.T→Ω→ℝ} {θ : ℝ→Ω→ℝ}
    {σ τ : Ω→Icc (0:ℝ) d.T} {B C : Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (hB : d.LocalizedBracketIntegralPiece hT.le μ ℱ M
      (d.progressiveRealExtension hT.le U) θ σ B)
    (hC : d.LocalizedBracketIntegralPiece hT.le μ ℱ M
      (d.progressiveRealExtension hT.le U) θ τ C)
    (hMc : ∀ω,Continuous (M · ω)) (hU : IsStronglyProgressive ℱ U)
    (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2)) (hθn:∀s ω,0≤θ s ω)
    (hσ : IsStoppingTime ℱ (fun ω=>(σ ω:WithTop (Icc (0:ℝ) d.T))))
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))))
    (hst : ∀ᵐω∂μ,σ ω≤τ ω) :
    ∀ᵐω∂μ,∀t,t≤σ ω→B ω t=C ω t := by
  apply d.finiteBracketIntegrals_eq_before_stop hT μ ℱ
    (fun t ω=>M (min t (σ ω)) ω) (fun t ω=>M (min t (τ ω)) ω)
    (d.stoppedBracketDensity θ σ) (d.stoppedBracketDensity θ τ)
    hB.driver_martingale hC.driver_martingale
    (d.stoppedBracketDensity_measurable θ hθm σ (d.finite_stoppingTime_measurable ℱ σ hσ))
    (d.stoppedBracketDensity_measurable θ hθm τ (d.finite_stoppingTime_measurable ℱ τ hτ))
    hB.density_integrable hC.density_integrable
    (ae_of_all _ (fun w=>indicator_nonneg (fun _ _=>hθn _ _) _))
    (ae_of_all _ (fun w=>indicator_nonneg (fun _ _=>hθn _ _) _))
    hB.driver_compensator hC.driver_compensator hB.driver_memLp hC.driver_memLp
    (fun ω=>(hMc ω).comp (continuous_id.min continuous_const))
    (fun ω=>(hMc ω).comp (continuous_id.min continuous_const)) U
    (fun t ω=>B ω t) (fun t ω=>C ω t) hU hB.integral_property hC.integral_property
    hB.integral_martingale hC.integral_martingale
    (fun ω=>(B ω).continuous) (fun ω=>(C ω).continuous) σ hσ
  filter_upwards [hst] with ω hω
  intro t ht
  rw [min_eq_left ht,min_eq_left (ht.trans hω)]

/-- A finite piece is constant after its own stop, because its actual
quadratic compensator is frozen there. -/
theorem LocalizedBracketIntegralPiece.constant_after_stop
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {M : Icc (0:ℝ) d.T→Ω→ℝ} {F θ : ℝ→Ω→ℝ}
    {σ : Ω→Icc (0:ℝ) d.T} {B : Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (hB : d.LocalizedBracketIntegralPiece hT.le μ ℱ M F θ σ B)
    (hσ : IsStoppingTime ℱ (fun ω=>(σ ω:WithTop (Icc (0:ℝ) d.T)))) :
    ∀ᵐω∂μ,∀t,σ ω≤t→B ω t=B ω (σ ω) := by
  apply d.continuous_martingale_constant_after_stop hT μ ℱ
    (fun t ω=>B ω t) (fun t ω=>∫s in Ioc 0 t.1,(F s ω)^2*d.stoppedBracketDensity θ σ s ω)
    hB.integral_martingale hB.integral_compensator hB.integral_property.integral_memLp
    (fun ω=>(B ω).continuous) σ hσ
  apply ae_of_all
  intro ω s t hs hst
  rw [d.stoppedBracketDensity_weighted_primitive,d.stoppedBracketDensity_weighted_primitive,
    min_eq_right (hs.trans hst),min_eq_right hs]

end OriginalLSVCoefficientValues
end
end LSV
