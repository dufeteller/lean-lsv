import LSV.LocalizedStoppingL2Convergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Exact orthogonality at a bounded stopping time, derived from the
verified conditional optional-sampling identity. This is the key quantitative
identity for removing the normalizing localizers. -/
theorem continuous_martingale_stopping_pythagoras
    (d:OriginalLSVCoefficientValues) (hT:0<d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀ω,Continuous (M · ω)) (hM2:MemLp (M ⟨d.T,hT.le,le_rfl⟩) 2 μ)
    (τ:Ω→Icc (0:ℝ) d.T)
    (hτ:IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T)))) :
    (∫ω,(M ⟨d.T,hT.le,le_rfl⟩ ω-M (τ ω) ω)^2 ∂μ)=
      (∫ω,(M ⟨d.T,hT.le,le_rfl⟩ ω)^2 ∂μ)-(∫ω,(M (τ ω) ω)^2 ∂μ) := by
  letI:Nonempty (Icc (0:ℝ) d.T):=⟨⟨0,le_rfl,hT.le⟩⟩
  let X:=M ⟨d.T,hT.le,le_rfl⟩
  let Y:=fun ω=>M (τ ω) ω
  have hY2:MemLp Y 2 μ:=(d.continuous_martingale_stopping_square_le hT μ ℱ M hM hc hM2 τ hτ).1
  have hYm:StronglyMeasurable[hτ.measurableSpace] Y := by
    have hh:=measurable_stoppedValue (hM.stronglyAdapted.isStronglyProgressive_of_continuous hc) hτ
    have he:stoppedValue M (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T)))=Y := by
      funext ω
      unfold stoppedValue
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    rw [he] at hh
    exact hh.stronglyMeasurable
  have hce:=d.continuous_martingale_stopped_condExp hT μ ℱ M hM hc τ hτ
  have hmul:=condExp_mul_of_stronglyMeasurable_left hYm (hY2.integrable_mul hM2) (hM.integrable ⟨d.T,hT.le,le_rfl⟩)
  have hcross:(∫ω,Y ω*X ω ∂μ)=∫ω,(Y ω)^2 ∂μ := by
    rw [←integral_condExp hτ.measurableSpace_le]
    apply integral_congr_ae
    filter_upwards [hmul,hce] with ω h1 h2
    change μ[(fun ω=>Y ω*X ω)|hτ.measurableSpace] ω=Y ω*μ[X|hτ.measurableSpace] ω at h1
    change Y ω=μ[X|hτ.measurableSpace] ω at h2
    rw [h1,←h2]
    dsimp only [Y]
    ring
  have he:(fun ω=>(X ω-Y ω)^2)=(fun ω=>(X ω)^2-2*(Y ω*X ω)+(Y ω)^2) := by
    funext ω;ring
  change (∫ω,(X ω-Y ω)^2 ∂μ)=(∫ω,(X ω)^2 ∂μ)-(∫ω,(Y ω)^2 ∂μ)
  have hXX:Integrable (fun ω=>(X ω)^2) μ:=hM2.integrable_sq
  have hXY:Integrable (fun ω=>Y ω*X ω) μ:=hY2.integrable_mul hM2
  have hadd:=integral_add (hXX.sub (hXY.const_mul 2)) hY2.integrable_sq
  have hsub:=integral_sub hXX (hXY.const_mul 2)
  dsimp only [Pi.sub_apply] at hadd
  rw [he,hadd,hsub,integral_const_mul,hcross]
  ring

end OriginalLSVCoefficientValues
end
end LSV
