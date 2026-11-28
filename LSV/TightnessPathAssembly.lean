import LSV.PlanarTightnessFromStopped
import LSV.ScalarFiniteHorizonTightness
import LSV.PlanarPathMartingaleTime

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Joint tightness of two functions of the same random object needs no
independence hypothesis. -/
theorem isTight_image_pair {ι Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    (P : ι→ProbabilityMeasure Ω) (X : ι→Ω→E) (Y : ι→Ω→F)
    (hX : ∀i,Measurable (X i)) (hY : ∀i,Measurable (Y i))
    (htX : IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (X i))))
    (htY : IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (Y i)))) :
    IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (fun ω=>(X i ω,Y i ω)))) := by
  let Q := range (fun i=>(P i:Measure Ω).map (fun ω=>(X i ω,Y i ω)))
  have hfst : Measure.fst '' Q=range (fun i=>(P i:Measure Ω).map (X i)) := by
    rw [←range_comp]
    congr 1
    funext i
    change ((P i:Measure Ω).map (fun ω=>(X i ω,Y i ω))).map Prod.fst=_
    rw [Measure.map_map measurable_fst ((hX i).prodMk (hY i))]
    rfl
  have hsnd : Measure.snd '' Q=range (fun i=>(P i:Measure Ω).map (Y i)) := by
    rw [←range_comp]
    congr 1
    funext i
    change ((P i:Measure Ω).map (fun ω=>(X i ω,Y i ω))).map Prod.snd=_
    rw [Measure.map_map measurable_snd ((hX i).prodMk (hY i))]
    rfl
  exact IsTightMeasureSet.prodMk (hfst.symm ▸ htX) (hsnd.symm ▸ htY)

theorem isTight_image_continuous {ι Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [T2Space F]
    (P : ι→ProbabilityMeasure Ω) (X : ι→Ω→E) (hX : ∀i,Measurable (X i))
    (ht : IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (X i))))
    (f : E→F) (hf : Continuous f) :
    IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (fun ω=>f (X i ω)))) := by
  have hh := ht.map hf
  have he : Measure.map f '' range (fun i=>(P i:Measure Ω).map (X i))=
      range (fun i=>(P i:Measure Ω).map (fun ω=>f (X i ω))) := by
    rw [←range_comp]
    congr 1
    funext i
    exact Measure.map_map hf.measurable (hX i)
  exact he ▸ hh

theorem isTight_image_add {ι Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    [SecondCountableTopology E]
    [Add E] [ContinuousAdd E]
    (P : ι→ProbabilityMeasure Ω) (X Y : ι→Ω→E)
    (hX : ∀i,Measurable (X i)) (hY : ∀i,Measurable (Y i))
    (htX : IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (X i))))
    (htY : IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (Y i)))) :
    IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (fun ω=>X i ω+Y i ω))) :=
  isTight_image_continuous P (fun i ω=>(X i ω,Y i ω))
    (fun i=>(hX i).prodMk (hY i)) (isTight_image_pair P X Y hX hY htX htY)
    (fun z:E×E=>z.1+z.2) (by fun_prop)

/-- Coordinate projection of a finite-horizon planar path. -/
def planarPathProjection (T : ℝ) (i : Fin 2) (u : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    C(Icc (0:ℝ) T,ℝ) :=
  ⟨fun t=>planarPathCoordinate i (u t),(planarPathCoordinate_continuous i).comp u.continuous⟩

theorem planarPathProjection_continuous (T : ℝ) (i : Fin 2) :
    Continuous (planarPathProjection T i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w:C(Icc (0:ℝ) T,ℝ×ℝ)×Icc (0:ℝ) T=>planarPathCoordinate i (w.1 w.2))
  exact (planarPathCoordinate_continuous i).comp (by fun_prop)

/-- Assemble two tight scalar path components into their planar path. -/
theorem isTight_image_planar_join {ι Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ) (P : ι→ProbabilityMeasure Ω)
    (X Y : ι→Ω→C(Icc (0:ℝ) T,ℝ))
    (hX : ∀i,Measurable (X i)) (hY : ∀i,Measurable (Y i))
    (htX : IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (X i))))
    (htY : IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (Y i)))) :
    IsTightMeasureSet (range (fun i=>(P i:Measure Ω).map (fun ω=>(X i ω).prodMk (Y i ω)))) := by
  apply isTight_image_continuous P (fun i ω=>(X i ω,Y i ω))
    (fun i=>(hX i).prodMk (hY i)) (isTight_image_pair P X Y hX hY htX htY)
    (fun z:C(Icc (0:ℝ) T,ℝ)×C(Icc (0:ℝ) T,ℝ)=>z.1.prodMk z.2)
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w:(C(Icc (0:ℝ) T,ℝ)×C(Icc (0:ℝ) T,ℝ))×Icc (0:ℝ) T=>
    (w.1.1 w.2,w.1.2 w.2))
  fun_prop

end
end LSV
