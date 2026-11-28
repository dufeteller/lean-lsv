import LSV.LocalizedUnitClockIntegralUniqueness
import LSV.LocalizedBracketResidualMaximal

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Construct an approximating integral at the same exit and control its
uniform distance from the existing local integral. The original bound may
depend on the fixed approximation; the error uses only the energy difference. -/
theorem IsContinuousLocalUnitClockItoIntegral.exists_stopped_approximation
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W U : Icc (0:ℝ) d.T → Ω → ℝ}
    {I : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le U) I)
    (hcomplete : relativeCompletedFiltration μ ℱ=ℱ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t, MemLp (W t) 2 μ) (hc : ∀ω, Continuous (W · ω))
    (hU : IsStronglyProgressive ℱ U) (C : ℝ) (hC : 0≤C) (hb : ∀t ω, |U t ω|≤C)
    (V : Icc (0:ℝ) d.T → Ω → ℝ) (hV : IsStronglyProgressive ℱ V)
    (D : ℝ) (hD : 0≤D) (hvb : ∀t ω, |V t ω|≤D)
    (τ : Ω → Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T)))) :
    ∃ B : Ω → C(Icc (0:ℝ) d.T,ℝ),
      d.LocalizedBracketIntegralPiece hT.le μ ℱ W
        (d.progressiveRealExtension hT.le V) (fun _ _=>1) τ B ∧
      Integrable (fun ω => ‖scalarStoppedPath (τ ω) (I ω)-B ω‖^2) μ ∧
      (∫ω, ‖scalarStoppedPath (τ ω) (I ω)-B ω‖^2 ∂μ) ≤
        4*(∫w, (d.progressiveRealExtension hT.le U w.2 w.1-
          d.progressiveRealExtension hT.le V w.2 w.1)^2
          ∂d.bracketEnergyMeasure μ (d.stoppedBracketDensity (fun _ _=>1) τ)) := by
  obtain ⟨A,hA⟩ := d.unitClock_exists_stopped_piece hT μ ℱ hcomplete W U
    hW hQ hW2 hc hU C hC hb τ hτ
  obtain ⟨B,hB⟩ := d.unitClock_exists_stopped_piece hT μ ℱ hcomplete W V
    hW hQ hW2 hc hV D hD hvb τ hτ
  have he := hI.eq_stopped_piece (hT:=hT) hA hτ hW hQ hW2 hc hU
  have hp : ∀ᵐω∂μ, scalarStoppedPath (τ ω) (I ω)=A ω := he.mono (fun ω h => by
    apply ContinuousMap.ext
    intro t
    exact h t)
  have hn : (fun ω => ‖A ω-B ω‖^2)=ᵐ[μ]
      (fun ω => ‖scalarStoppedPath (τ ω) (I ω)-B ω‖^2) :=
    hp.mono (fun ω h => by dsimp only; rw [h])
  obtain ⟨hi,hbudget⟩ := hA.residual_maximal_energy (hT:=hT) hB hτ
  exact ⟨B,hB,hi.congr hn,(integral_congr_ae hn).symm.trans_le hbudget⟩

end OriginalLSVCoefficientValues
end
end LSV
