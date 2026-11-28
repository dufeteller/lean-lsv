import LSV.LocalizedItoIntegrandCongruence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A complete stopped piece survives changes of its integrand on a common
time-null set, including its actual quadratic-compensator certificate. -/
theorem LocalizedBracketIntegralPiece.congr_integrand_time_ae
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F G θ : ℝ→Ω→ℝ}
    {τ : Ω→Icc (0:ℝ) d.T} {B : Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (hB : d.LocalizedBracketIntegralPiece hT μ ℱ W F θ τ B)
    (hG : Measurable (fun w:ℝ×Ω=>G w.1 w.2))
    (he : ∀ω,(fun s=>F s ω)=ᵐ[volume.restrict (Ioc 0 d.T)](fun s=>G s ω)) :
    d.LocalizedBracketIntegralPiece hT μ ℱ W G θ τ B := by
  refine ⟨hB.driver_martingale,hB.driver_memLp,hB.density_integrable,
    hB.driver_compensator,hB.measurable_integral,hB.integral_martingale,
    hB.integral_property.congr_integrand_time_ae hG he,?_⟩
  have heq : (fun t ω=>(B ω t)^2-
      ∫s in Ioc 0 t.1,(G s ω)^2*d.stoppedBracketDensity θ τ s ω) =
      (fun t ω=>(B ω t)^2-
      ∫s in Ioc 0 t.1,(F s ω)^2*d.stoppedBracketDensity θ τ s ω) := by
    funext t ω
    congr 1
    apply integral_congr_ae
    exact (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl t.2.2)
      (he ω)).mono (fun _ hs=>by dsimp only at hs ⊢; rw [hs])
  rw [heq]
  exact hB.integral_compensator

end OriginalLSVCoefficientValues
end
end LSV
