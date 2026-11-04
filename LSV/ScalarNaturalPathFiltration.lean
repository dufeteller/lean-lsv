import LSV.ScalarEulerMartingaleTests
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarStopTime {T : ℝ} (s : Icc (0:ℝ) T) : C(Icc (0:ℝ) T,Icc (0:ℝ) T) :=
  ⟨fun u=>min u s,by fun_prop⟩

def scalarStoppedPath {T : ℝ} (s : Icc (0:ℝ) T) : C(Icc (0:ℝ) T,ℝ) → C(Icc (0:ℝ) T,ℝ) :=
  fun z=>z.comp (scalarStopTime s)

theorem scalarStoppedPath_continuous {T : ℝ} (s : Icc (0:ℝ) T) : Continuous (scalarStoppedPath s) :=
  ContinuousMap.continuous_precomp (scalarStopTime s)

theorem scalarStoppedPath_apply {T : ℝ} (s u : Icc (0:ℝ) T) (z : C(Icc (0:ℝ) T,ℝ)) :
    scalarStoppedPath s z u=z (min u s) := rfl

theorem scalarStoppedPath_past {T : ℝ} (s : Icc (0:ℝ) T) (F : C(Icc (0:ℝ) T,ℝ) → ℝ) :
    ScalarPathPast s (fun z=>F (scalarStoppedPath s z)) := by
  intro z w hw
  apply congrArg F
  ext u
  exact hw (min u s) (min_le_right _ _)

def scalarNaturalPathFiltration (T : ℝ) : Filtration (Icc (0:ℝ) T)
    (inferInstance : MeasurableSpace C(Icc (0:ℝ) T,ℝ)) :=
  Filtration.natural (fun u (z:C(Icc (0:ℝ) T,ℝ))=>z u) (fun u=>(by fun_prop : Continuous (fun z:C(Icc (0:ℝ) T,ℝ)=>z u)).stronglyMeasurable)

/-- The natural coordinate filtration is exactly the information in the
stopped continuous path. -/
theorem scalarNaturalPathFiltration_eq_comap (T : ℝ) (s : Icc (0:ℝ) T) :
    scalarNaturalPathFiltration T s=MeasurableSpace.comap (scalarStoppedPath s) inferInstance := by
  apply le_antisymm
  · change (⨆ u≤s,MeasurableSpace.comap (fun z:C(Icc (0:ℝ) T,ℝ)=>z u) inferInstance)≤_
    apply iSup₂_le
    intro u hu
    apply MeasurableSpace.comap_le_comap_of_eq_comp (fun z:C(Icc (0:ℝ) T,ℝ)=>z u)
      (by fun_prop : Continuous (fun z:C(Icc (0:ℝ) T,ℝ)=>z u)).measurable
    funext z
    simp only [Function.comp_apply,scalarStoppedPath_apply,min_eq_left hu]
  · apply Measurable.comap_le
    apply (@ContinuousMap.measurable_iff_eval (Icc (0:ℝ) T) ℝ _ _ _ _ _ _ _ _
      C(Icc (0:ℝ) T,ℝ) (scalarNaturalPathFiltration T s) (scalarStoppedPath s)).mpr
    intro u
    change Measurable[scalarNaturalPathFiltration T s] (fun z:C(Icc (0:ℝ) T,ℝ)=>z (min u s))
    apply Measurable.mono (comap_measurable (fun z:C(Icc (0:ℝ) T,ℝ)=>z (min u s))) _ le_rfl
    exact le_iSup_of_le (min u s) (le_iSup_of_le (min_le_right u s) le_rfl)

/-- A continuous observable depending only on the past is strongly measurable
for the actual natural filtration. -/
theorem scalarPathPast_stronglyMeasurable {T : ℝ} (s : Icc (0:ℝ) T)
    (F : C(Icc (0:ℝ) T,ℝ) → ℝ) (hF : Continuous F) (hp : ScalarPathPast s F) :
    StronglyMeasurable[scalarNaturalPathFiltration T s] F := by
  rw [scalarNaturalPathFiltration_eq_comap]
  have he : F=(fun z=>F (scalarStoppedPath s z)) := by
    funext z
    apply hp
    intro u hu
    change z u=z (min u s)
    rw [min_eq_left (show u≤s from hu)]
  rw [he]
  exact (hF.measurable.comp (comap_measurable _)).stronglyMeasurable

end
end LSV
