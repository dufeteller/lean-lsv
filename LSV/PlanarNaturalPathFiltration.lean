import LSV.PlanarGaussianPath
import LSV.ScalarNaturalPathFiltration
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An observable depends only on the planar path up to the given time. -/
def PlanarPathPast {T : ℝ} (s : ℝ) (F : C(Icc (0:ℝ) T,ℝ×ℝ) → ℝ) : Prop :=
  ∀ z w,(∀ u : Icc (0:ℝ) T,u.1≤s→z u=w u)→F z=F w

def planarStoppedPath {T : ℝ} (s : Icc (0:ℝ) T) : C(Icc (0:ℝ) T,ℝ×ℝ) → C(Icc (0:ℝ) T,ℝ×ℝ) :=
  fun z=>z.comp (scalarStopTime s)

theorem planarStoppedPath_continuous {T : ℝ} (s : Icc (0:ℝ) T) : Continuous (planarStoppedPath s) :=
  ContinuousMap.continuous_precomp (scalarStopTime s)

theorem planarStoppedPath_apply {T : ℝ} (s u : Icc (0:ℝ) T) (z : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    planarStoppedPath s z u=z (min u s) := rfl

theorem planarStoppedPath_past {T : ℝ} (s : Icc (0:ℝ) T) (F : C(Icc (0:ℝ) T,ℝ×ℝ) → ℝ) :
    PlanarPathPast s (fun z=>F (planarStoppedPath s z)) := by
  intro z w hw
  apply congrArg F
  apply ContinuousMap.ext
  intro u
  exact hw (min u s) (min_le_right _ _)

def planarNaturalPathFiltration (T : ℝ) : Filtration (Icc (0:ℝ) T)
    (inferInstance : MeasurableSpace C(Icc (0:ℝ) T,ℝ×ℝ)) :=
  Filtration.natural (fun u (z:C(Icc (0:ℝ) T,ℝ×ℝ))=>z u) (fun u=>(by fun_prop : Continuous (fun z:C(Icc (0:ℝ) T,ℝ×ℝ)=>z u)).stronglyMeasurable)

/-- The natural coordinate filtration is exactly the information in the
stopped continuous path. -/
theorem planarNaturalPathFiltration_eq_comap (T : ℝ) (s : Icc (0:ℝ) T) :
    planarNaturalPathFiltration T s=MeasurableSpace.comap (planarStoppedPath s) inferInstance := by
  apply le_antisymm
  · change (⨆ u≤s,MeasurableSpace.comap (fun z:C(Icc (0:ℝ) T,ℝ×ℝ)=>z u) inferInstance)≤_
    apply iSup₂_le
    intro u hu
    apply MeasurableSpace.comap_le_comap_of_eq_comp (fun z:C(Icc (0:ℝ) T,ℝ×ℝ)=>z u)
      (by fun_prop : Continuous (fun z:C(Icc (0:ℝ) T,ℝ×ℝ)=>z u)).measurable
    funext z
    simp only [Function.comp_apply,planarStoppedPath_apply,min_eq_left hu]
  · apply Measurable.comap_le
    apply (@ContinuousMap.measurable_iff_eval (Icc (0:ℝ) T) (ℝ×ℝ) _ _ _ _ _ _ _ _
      C(Icc (0:ℝ) T,ℝ×ℝ) (planarNaturalPathFiltration T s) (planarStoppedPath s)).mpr
    intro u
    change Measurable[planarNaturalPathFiltration T s] (fun z:C(Icc (0:ℝ) T,ℝ×ℝ)=>z (min u s))
    apply Measurable.mono (comap_measurable (fun z:C(Icc (0:ℝ) T,ℝ×ℝ)=>z (min u s))) _ le_rfl
    exact le_iSup_of_le (min u s) (le_iSup_of_le (min_le_right u s) le_rfl)

/-- A Borel observable depending only on the past is strongly measurable
for the actual natural filtration. Spatial continuity is not needed. -/
theorem planarPathPast_stronglyMeasurable_of_measurable {T : ℝ} (s : Icc (0:ℝ) T)
    (F : C(Icc (0:ℝ) T,ℝ×ℝ) → ℝ) (hF : Measurable F) (hp : PlanarPathPast s F) :
    StronglyMeasurable[planarNaturalPathFiltration T s] F := by
  rw [planarNaturalPathFiltration_eq_comap]
  have he : F=(fun z=>F (planarStoppedPath s z)) := by
    funext z
    apply hp
    intro u hu
    change z u=z (min u s)
    rw [min_eq_left (show u≤s from hu)]
  rw [he]
  exact (hF.comp (comap_measurable _)).stronglyMeasurable

/-- Compatibility with the continuous-observable interface. -/
theorem planarPathPast_stronglyMeasurable {T : ℝ} (s : Icc (0:ℝ) T)
    (F : C(Icc (0:ℝ) T,ℝ×ℝ) → ℝ) (hF : Continuous F) (hp : PlanarPathPast s F) :
    StronglyMeasurable[planarNaturalPathFiltration T s] F :=
  planarPathPast_stronglyMeasurable_of_measurable s F hF.measurable hp

end
end LSV
