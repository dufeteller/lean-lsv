import LSV.ScalarEulerUnitPath
import LSV.ContinuousPathMomentTightness
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Reuse the unit-interval moment criterion on every positive finite
horizon through the existing inverse time-rescaling maps. The initial law
is arbitrary and is not required to have any moments. -/
theorem continuousPath_finiteHorizon_isTight_of_fourth_moment
    {ι : Type*} (T : ℝ) (hT : 0<T)
    (P : ι→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ)) (μ₀ : ProbabilityMeasure ℝ)
    (C : ℝ) (hC : 0≤C)
    (hinit : ∀i,(P i).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀)
    (hm : ∀i,∀s t:Icc (0:ℝ) T,
      (∫⁻f, ENNReal.ofReal ((f t-f s)^4) ∂(P i:Measure C(Icc (0:ℝ) T,ℝ))) ≤
        ENNReal.ofReal (C*(t.1-s.1)^2)) :
    IsTightMeasureSet (range (fun i=>(P i:Measure C(Icc (0:ℝ) T,ℝ)))) := by
  let Q := fun i => (P i).map (scalarPathToUnit T hT)
  have hi (i) : (Q i).map (fun f=>f ⟨0,by norm_num⟩)=μ₀ := by
    apply Subtype.ext
    change ((P i:Measure C(Icc (0:ℝ) T,ℝ)).map (scalarPathToUnit T hT)).map
      (fun f=>f ⟨0,by norm_num⟩)=(μ₀:Measure ℝ)
    rw [Measure.map_map (ContinuousMap.measurable_eval _) (scalarPathToUnit_continuous T hT).measurable]
    convert congrArg (fun ν : ProbabilityMeasure ℝ => (ν:Measure ℝ)) (hinit i) using 1
    congr 1
    funext f
    change f ⟨T*0,_⟩=f ⟨0,_⟩
    congr 1
    apply Subtype.ext
    ring
  have hmoment (i) (s t : ScalarUnitTime) :
      (∫⁻f, ENNReal.ofReal ((f t-f s)^4) ∂(Q i:Measure C(ScalarUnitTime,ℝ))) ≤
        ENNReal.ofReal ((C*T^2)*(t.1-s.1)^2) := by
    change (∫⁻f, ENNReal.ofReal ((f t-f s)^4)
      ∂(P i:Measure C(Icc (0:ℝ) T,ℝ)).map (scalarPathToUnit T hT))≤_
    rw [lintegral_map (by fun_prop) (scalarPathToUnit_continuous T hT).measurable]
    convert hm i (scalarTimeScale T hT s) (scalarTimeScale T hT t) using 1
    · rfl
    · apply congrArg ENNReal.ofReal
      change C*T^2*(t.1-s.1)^2=C*(T*t.1-T*s.1)^2
      ring
  have ht := continuousPath_isTight_of_fourth_moment Q μ₀ (C*T^2) (by positivity) hi hmoment
  have hback := ht.map (scalarPathFromUnit_continuous T hT)
  have he : Measure.map (scalarPathFromUnit T hT) ''
      range (fun i=>(Q i:Measure C(ScalarUnitTime,ℝ))) =
      range (fun i=>(P i:Measure C(Icc (0:ℝ) T,ℝ))) := by
    rw [←range_comp]
    congr 1
    funext i
    change ((P i:Measure C(Icc (0:ℝ) T,ℝ)).map (scalarPathToUnit T hT)).map
      (scalarPathFromUnit T hT)=(P i:Measure C(Icc (0:ℝ) T,ℝ))
    rw [Measure.map_map (scalarPathFromUnit_continuous T hT).measurable
      (scalarPathToUnit_continuous T hT).measurable]
    have hid : scalarPathFromUnit T hT ∘ scalarPathToUnit T hT=id :=
      funext (scalarPathFromUnit_toUnit T hT)
    rw [hid,Measure.map_id]
  exact he ▸ hback

end
end LSV
