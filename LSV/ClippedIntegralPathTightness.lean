import LSV.BoundedStoppedEnergyClock
import LSV.ScalarFiniteHorizonTightness

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- At a fixed clipping threshold, the actual continuous truncated integral
laws are tight on [0,T], even with varying drivers, localizers and sample
probabilities. Their zero initial law and moment budgets are conclusions. -/
theorem clipped_integral_path_laws_isTight
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) [Fact ((0:ℝ)≤d.T)]
    {ι Ω : Type*} [MeasurableSpace Ω]
    (P : ι→ProbabilityMeasure Ω)
    (ℱ : ι→Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : ι→Icc (0:ℝ) d.T→Ω→ℝ) (f : ι→ℝ→Ω→ℝ)
    (τ : ι→Ω→Icc (0:ℝ) d.T) (B : ι→Ω→C(Icc (0:ℝ) d.T,ℝ))
    (K : ℝ) (hK : 0≤K) (ε : ι→ℝ) (hε : ∀i, ε i≤1)
    (hB : ∀i, d.LocalizedBracketIntegralPiece hT.le (P i:Measure Ω) (ℱ i) (W i)
      (fun s ω=>Real.sqrt (clip K (f i s ω-ε i)+ε i)) (fun _ _=>1) (τ i) (B i)) :
    IsTightMeasureSet (range (fun i=>((P i).map (B i):Measure C(Icc (0:ℝ) d.T,ℝ)))) := by
  let Q := fun i => (P i).map (B i)
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0,by infer_instance⟩
  have hinit (i) : (Q i).map (fun g=>g ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ := by
    apply Subtype.ext
    change ((P i:Measure Ω).map (B i)).map (fun g=>g ⟨0,⟨le_rfl,hT.le⟩⟩)=Measure.dirac 0
    rw [Measure.map_map (ContinuousMap.measurable_eval _) (hB i).measurable_integral]
    have hz : (fun ω=>B i ω ⟨0,⟨le_rfl,hT.le⟩⟩)=ᵐ[(P i:Measure Ω)](fun _=>0) :=
      (hB i).integral_property.initial_zero
    exact (Measure.map_congr hz).trans (by simp [Measure.map_const])
  have hfour (i) (s t:Icc (0:ℝ) d.T) :
      Integrable (fun ω=>(B i ω t-B i ω s)^4) (P i:Measure Ω) ∧
      (∫ω,(B i ω t-B i ω s)^4 ∂(P i:Measure Ω))≤8*(K+1)^2*(t.1-s.1)^2 := by
    by_cases hst : s≤t
    · exact (hB i).clipped_diffusion_fourth_bound (hT:=hT) hK (hε i) s t hst
    · have hts := (hB i).clipped_diffusion_fourth_bound (hT:=hT) hK (hε i) t s (le_of_not_ge hst)
      have he : (fun ω=>(B i ω t-B i ω s)^4)=(fun ω=>(B i ω s-B i ω t)^4) := by
        funext ω
        ring
      have ht : (t.1-s.1)^2=(s.1-t.1)^2 := by ring
      rw [he,ht]
      exact hts
  apply continuousPath_finiteHorizon_isTight_of_fourth_moment d.T hT Q μ₀
    (8*(K+1)^2) (by positivity) hinit
  intro i s t
  change (∫⁻g,ENNReal.ofReal ((g t-g s)^4) ∂(P i:Measure Ω).map (B i))≤_
  rw [lintegral_map (by fun_prop) (hB i).measurable_integral]
  rw [←ofReal_integral_eq_lintegral_ofReal (hfour i s t).1
    (ae_of_all _ (fun _=>by positivity))]
  exact ENNReal.ofReal_le_ofReal (hfour i s t).2

end OriginalLSVCoefficientValues
end
end LSV
