import LSV.PlanarGaussianPath
import LSV.ContinuousPathMomentTightness

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

def planarUnitPathFst (f : C(ScalarUnitTime,ℝ×ℝ)) : C(ScalarUnitTime,ℝ) :=
  ⟨fun t=>(f t).1,f.continuous.fst⟩

def planarUnitPathSnd (f : C(ScalarUnitTime,ℝ×ℝ)) : C(ScalarUnitTime,ℝ) :=
  ⟨fun t=>(f t).2,f.continuous.snd⟩

def planarUnitPathSplit (f : C(ScalarUnitTime,ℝ×ℝ)) :
    C(ScalarUnitTime,ℝ)×C(ScalarUnitTime,ℝ) :=
  (planarUnitPathFst f,planarUnitPathSnd f)

def planarUnitPathJoin (f : C(ScalarUnitTime,ℝ)×C(ScalarUnitTime,ℝ)) :
    C(ScalarUnitTime,ℝ×ℝ) := f.1.prodMk f.2

theorem planarUnitPathFst_continuous : Continuous planarUnitPathFst := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w : C(ScalarUnitTime,ℝ×ℝ)×ScalarUnitTime=>(w.1 w.2).1)
  fun_prop

theorem planarUnitPathSnd_continuous : Continuous planarUnitPathSnd := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w : C(ScalarUnitTime,ℝ×ℝ)×ScalarUnitTime=>(w.1 w.2).2)
  fun_prop

theorem planarUnitPathSplit_continuous : Continuous planarUnitPathSplit :=
  planarUnitPathFst_continuous.prodMk planarUnitPathSnd_continuous

theorem planarUnitPathJoin_continuous : Continuous planarUnitPathJoin := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w : (C(ScalarUnitTime,ℝ)×C(ScalarUnitTime,ℝ))×ScalarUnitTime=>
    (w.1.1 w.2,w.1.2 w.2))
  fun_prop

theorem planarUnitPathJoin_split (f : C(ScalarUnitTime,ℝ×ℝ)) :
    planarUnitPathJoin (planarUnitPathSplit f)=f := by
  apply ContinuousMap.ext
  intro t
  rfl

/-- Coordinate tightness implies tightness of the joint path laws, without
independence of their two coordinates. -/
theorem planarContinuousPath_isTight_of_coordinate_tight {ι : Type*}
    (P : ι→ProbabilityMeasure C(ScalarUnitTime,ℝ×ℝ))
    (hX : IsTightMeasureSet (range (fun i=>(P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathFst)))
    (hY : IsTightMeasureSet (range (fun i=>(P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathSnd))) :
    IsTightMeasureSet (range (fun i=>(P i : Measure C(ScalarUnitTime,ℝ×ℝ)))) := by
  let Q := range (fun i=>(P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathSplit)
  have hfst : Measure.fst '' Q=range (fun i=>(P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathFst) := by
    rw [←range_comp]
    congr 1
    funext i
    change ((P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathSplit).map Prod.fst=_
    rw [Measure.map_map measurable_fst planarUnitPathSplit_continuous.measurable]
    rfl
  have hsnd : Measure.snd '' Q=range (fun i=>(P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathSnd) := by
    rw [←range_comp]
    congr 1
    funext i
    change ((P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathSplit).map Prod.snd=_
    rw [Measure.map_map measurable_snd planarUnitPathSplit_continuous.measurable]
    rfl
  have hQ : IsTightMeasureSet Q:=IsTightMeasureSet.prodMk (hfst.symm ▸ hX) (hsnd.symm ▸ hY)
  have hJ:=hQ.map planarUnitPathJoin_continuous
  have he : Measure.map planarUnitPathJoin '' Q=range (fun i=>(P i : Measure C(ScalarUnitTime,ℝ×ℝ))) := by
    rw [←range_comp]
    congr 1
    funext i
    change ((P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathSplit).map planarUnitPathJoin=_
    rw [Measure.map_map planarUnitPathJoin_continuous.measurable planarUnitPathSplit_continuous.measurable]
    have hid : planarUnitPathJoin ∘ planarUnitPathSplit=id:=funext planarUnitPathJoin_split
    rw [hid]
    exact Measure.map_id
  exact he ▸ hJ

/-- The common initial law may have no finite moments. The fourth powers
only concern increments, and they imply tightness rather than assuming it. -/
theorem planarContinuousPath_isTight_of_fourth_moment {ι : Type*}
    (P : ι→ProbabilityMeasure C(ScalarUnitTime,ℝ×ℝ))
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (C : ℝ) (hC : 0≤C)
    (hinit : ∀i,(P i).map (fun f=>f ⟨0,by norm_num⟩)=μ₀)
    (hX : ∀i,∀s t : ScalarUnitTime,
      (∫⁻f,ENNReal.ofReal (((f t).1-(f s).1)^4) ∂(P i : Measure C(ScalarUnitTime,ℝ×ℝ)))≤
        ENNReal.ofReal (C*(t.1-s.1)^2))
    (hY : ∀i,∀s t : ScalarUnitTime,
      (∫⁻f,ENNReal.ofReal (((f t).2-(f s).2)^4) ∂(P i : Measure C(ScalarUnitTime,ℝ×ℝ)))≤
        ENNReal.ofReal (C*(t.1-s.1)^2)) :
    IsTightMeasureSet (range (fun i=>(P i : Measure C(ScalarUnitTime,ℝ×ℝ)))) := by
  have hXi (i : ι) : ((P i).map planarUnitPathFst).map (fun f=>f ⟨0,by norm_num⟩)=μ₀.map Prod.fst := by
    apply Subtype.ext
    change (((P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathFst).map (fun f=>f ⟨0,by norm_num⟩))=
      (μ₀ : Measure (ℝ×ℝ)).map Prod.fst
    rw [Measure.map_map (ContinuousMap.measurable_eval _) planarUnitPathFst_continuous.measurable]
    have hh:=congrArg (fun ν : ProbabilityMeasure (ℝ×ℝ)=>(ν : Measure (ℝ×ℝ)).map Prod.fst) (hinit i)
    change ((P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map (fun f=>f ⟨0,by norm_num⟩)).map Prod.fst=_ at hh
    rw [Measure.map_map measurable_fst (ContinuousMap.measurable_eval _)] at hh
    exact hh
  have hYi (i : ι) : ((P i).map planarUnitPathSnd).map (fun f=>f ⟨0,by norm_num⟩)=μ₀.map Prod.snd := by
    apply Subtype.ext
    change (((P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathSnd).map (fun f=>f ⟨0,by norm_num⟩))=
      (μ₀ : Measure (ℝ×ℝ)).map Prod.snd
    rw [Measure.map_map (ContinuousMap.measurable_eval _) planarUnitPathSnd_continuous.measurable]
    have hh:=congrArg (fun ν : ProbabilityMeasure (ℝ×ℝ)=>(ν : Measure (ℝ×ℝ)).map Prod.snd) (hinit i)
    change ((P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map (fun f=>f ⟨0,by norm_num⟩)).map Prod.snd=_ at hh
    rw [Measure.map_map measurable_snd (ContinuousMap.measurable_eval _)] at hh
    exact hh
  have hXm (i : ι) (s t : ScalarUnitTime) :
      (∫⁻f,ENNReal.ofReal ((f t-f s)^4) ∂(((P i).map planarUnitPathFst) : Measure C(ScalarUnitTime,ℝ)))≤
        ENNReal.ofReal (C*(t.1-s.1)^2) := by
    change (∫⁻f,ENNReal.ofReal ((f t-f s)^4) ∂(P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathFst)≤_
    rw [lintegral_map (by fun_prop) planarUnitPathFst_continuous.measurable]
    exact hX i s t
  have hYm (i : ι) (s t : ScalarUnitTime) :
      (∫⁻f,ENNReal.ofReal ((f t-f s)^4) ∂(((P i).map planarUnitPathSnd) : Measure C(ScalarUnitTime,ℝ)))≤
        ENNReal.ofReal (C*(t.1-s.1)^2) := by
    change (∫⁻f,ENNReal.ofReal ((f t-f s)^4) ∂(P i : Measure C(ScalarUnitTime,ℝ×ℝ)).map planarUnitPathSnd)≤_
    rw [lintegral_map (by fun_prop) planarUnitPathSnd_continuous.measurable]
    exact hY i s t
  exact planarContinuousPath_isTight_of_coordinate_tight P
    (continuousPath_isTight_of_fourth_moment (fun i=>(P i).map planarUnitPathFst)
      (μ₀.map Prod.fst) C hC hXi hXm)
    (continuousPath_isTight_of_fourth_moment (fun i=>(P i).map planarUnitPathSnd)
      (μ₀.map Prod.snd) C hC hYi hYm)

end
end LSV
