import LSV.LocalizedLocalDriverPreparedPieces
import LSV.LocalizedStoppedBracketDensity
import LSV.LocalizedFiniteBracketIsometry
import LSV.DoobL2Continuous
import LSV.ScalarNormalizedMartingaleLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The difference of two genuine integral pieces on the same stopped
driver is controlled uniformly in time by their actual bracket energy.
Neither a residual martingale nor a residual isometry is assumed. -/
theorem LocalizedBracketIntegralPiece.residual_maximal_energy
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {τ : Ω → Icc (0:ℝ) d.T} {B C : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hB : d.LocalizedBracketIntegralPiece hT.le μ ℱ W F (fun _ _=>1) τ B)
    (hC : d.LocalizedBracketIntegralPiece hT.le μ ℱ W G (fun _ _=>1) τ C)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T)))) :
    Integrable (fun ω => ‖B ω-C ω‖^2) μ ∧
      (∫ω, ‖B ω-C ω‖^2 ∂μ) ≤
        4*(∫w, (F w.2 w.1-G w.2 w.1)^2
          ∂d.bracketEnergyMeasure μ (d.stoppedBracketDensity (fun _ _=>1) τ)) := by
  letI : Nonempty (Icc (0:ℝ) d.T) := ⟨⟨0,le_rfl,hT.le⟩⟩
  have hs := continuous_martingale_square_maximal μ ℱ
    (fun ω => B ω-C ω) (hB.measurable_integral.sub hC.measurable_integral)
    (hB.integral_martingale.sub hC.integral_martingale)
    (fun t => (hB.integral_property.integral_memLp t).sub
      (hC.integral_property.integral_memLp t)) ⟨d.T,hT.le,le_rfl⟩
    (d.scalarNormalizationGrid hT.le) (fun n=>n+1)
    (d.scalarNormalizationGrid_monotone hT) (d.scalarNormalizationGrid_end hT)
    (d.scalarNormalizationGrid_approximates hT)
  have hi := hB.integral_property.terminal_difference_isometry (hT:=hT)
    hC.integral_property hB.driver_martingale
    (d.stoppedBracketDensity_measurable _ measurable_const _
      (d.finite_stoppingTime_measurable ℱ τ hτ)) hB.density_integrable
    (ae_of_all _ (fun _ => indicator_nonneg (fun _ _=>by norm_num) _))
    hB.driver_compensator hB.driver_memLp
  exact ⟨hs.1, hs.2.trans_eq (congrArg (fun x : ℝ => 4*x) hi)⟩

end OriginalLSVCoefficientValues
end
end LSV
