import LSV.UniformGridItoMartingale
import LSV.ScalarStrongExistence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A Borel observable of a continuous path which only depends on its past
is measurable for the canonical past sigma-algebra. Spatial continuity of
the observable is unnecessary. -/
theorem scalarPathPast_stronglyMeasurable_of_measurable {T : ℝ} (s : Icc (0:ℝ) T)
    (F : C(Icc (0:ℝ) T,ℝ) → ℝ) (hF : Measurable F) (hp : ScalarPathPast s F) :
    StronglyMeasurable[scalarNaturalPathFiltration T s] F := by
  rw [scalarNaturalPathFiltration_eq_comap]
  have he : F=(fun z => F (scalarStoppedPath s z)) := by
    funext z
    apply hp
    intro u hu
    change z u=z (min u s)
    rw [min_eq_left (show u≤s from hu)]
  rw [he]
  exact (hF.comp (comap_measurable _)).stronglyMeasurable

namespace OriginalLSVCoefficientValues

/-- The actual compensated coordinate, kept as a continuous path rather
than a family of unrelated versions. -/
def scalarCompensatedPath (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (z : C(Icc (0:ℝ) d.T,ℝ)) : C(Icc (0:ℝ) d.T,ℝ) :=
  ⟨fun t => d.scalarPathCompensated hT t z,d.scalarPathCompensated_continuous_time hT z⟩

theorem scalarCompensatedPath_apply (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (z : C(Icc (0:ℝ) d.T,ℝ)) (t : Icc (0:ℝ) d.T) :
    d.scalarCompensatedPath hT z t=d.scalarPathCompensated hT t z := rfl

theorem scalarPathCompensated_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) : Measurable (d.scalarPathCompensated hT t) := by
  unfold scalarPathCompensated
  exact ((ContinuousMap.measurable_eval t).sub
    (ContinuousMap.measurable_eval (⟨0,le_rfl,hT⟩ : Icc (0:ℝ) d.T))).add
      ((d.scalarPathBracket_measurable hT t).div_const 2)

theorem scalarCompensatedPath_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T) :
    Measurable (d.scalarCompensatedPath hT) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact d.scalarPathCompensated_measurable hT t

/-- The compensated coordinate of any scalar solution is adapted, derived
from adaptation of X and the nonanticipative bracket functional. No moment
of X_0, time continuity of a, or extra adaptation hypothesis is needed. -/
theorem IsScalarItoSolution.compensated_adapted
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {X : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hX : d.IsScalarItoSolution hT μ ℱ W X) :
    StronglyAdapted ℱ (fun t ω => d.scalarPathCompensated hT t (X ω)) := by
  intro t
  have hp := scalarPath_measurable_past_of_stronglyAdapted d.T ℱ X hX.adapted t
  have hf := scalarPathPast_stronglyMeasurable_of_measurable t _
    (d.scalarPathCompensated_measurable hT t) (d.scalarPathCompensated_past hT t)
  exact hf.comp_measurable hp

theorem IsScalarItoSolution.compensated_martingale
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {X : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hW : Martingale W ℱ μ) (hW2 : ∀ t,MemLp (W t) 2 μ) :
    Martingale (fun t ω => d.scalarPathCompensated hT.le t (X ω)) ℱ μ :=
  hX.integral.martingale (hT:=hT) hX.compensated_adapted hW hW2

/-- Maximal Itô energy for the compensated coordinate of the same scalar
solution, on every prefix [0,t]. -/
theorem IsScalarItoSolution.compensated_maximal_energy
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {X : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    Integrable (fun ω => ‖scalarStoppedPath t (d.scalarCompensatedPath hT.le (X ω))‖^2) μ ∧
      (∫ ω,‖scalarStoppedPath t (d.scalarCompensatedPath hT.le (X ω))‖^2 ∂μ)≤
        4*(∫ ω,(∫ s in Ioc 0 t.1,(d.scalarDiffusionReal hT.le s (X ω))^2) ∂μ) := by
  exact hX.integral.maximal_energy (hT:=hT)
    (J:=fun ω => d.scalarCompensatedPath hT.le (X ω))
    ((d.scalarCompensatedPath_measurable hT.le).comp hX.measurable)
    hX.compensated_adapted hW hQ hW2 t

/-- A uniform compensated-path budget, valid even for an initial law with
no finite moments. Only the bounded local variance enters the constant. -/
theorem IsScalarItoSolution.compensated_maximal_bound
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {X : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    (∫ ω,‖scalarStoppedPath t (d.scalarCompensatedPath hT.le (X ω))‖^2 ∂μ)≤4*d.amax*t.1 := by
  have hm := hX.integral.integrand_measurable
  have hb (s ω) : |d.scalarDiffusionReal hT.le s (X ω)|≤Real.sqrt d.amax :=
    d.scalarDiffusionReal_bound hT.le s (X ω)
  have hi := bounded_time_law_square_integrable μ t.1 t.2.1 _ hm (Real.sqrt d.amax) hb
  have hbound := integral_mono hi (integrable_const ((Real.sqrt d.amax)^2*t.1))
    (fun ω => (bounded_time_square_bounds t.1 t.2.1 _ hm (Real.sqrt d.amax) hb ω).2)
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
    Real.sq_sqrt (d.amin_pos.le.trans d.amin_le_amax)] at hbound
  have he := (hX.compensated_maximal_energy (hT:=hT) hW hQ hW2 t).2
  linarith

/-- Prefix supremum of the difference of the two compensated coordinates.
This conclusion concerns the same two solutions and the same Brownian
motion; no equality of their initial values is required. -/
theorem IsScalarItoSolution.compensated_difference_maximal_energy
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {X Y : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    Integrable (fun ω => ‖scalarStoppedPath t
      (d.scalarCompensatedPath hT.le (X ω)-d.scalarCompensatedPath hT.le (Y ω))‖^2) μ ∧
      (∫ ω,‖scalarStoppedPath t
        (d.scalarCompensatedPath hT.le (X ω)-d.scalarCompensatedPath hT.le (Y ω))‖^2 ∂μ)≤
        4*(∫ ω,(∫ s in Ioc 0 t.1,
          (d.scalarDiffusionReal hT.le s (X ω)-d.scalarDiffusionReal hT.le s (Y ω))^2) ∂μ) := by
  exact hX.integral.difference_maximal_energy (hT:=hT)
    (J:=fun ω => d.scalarCompensatedPath hT.le (X ω))
    (K:=fun ω => d.scalarCompensatedPath hT.le (Y ω)) hY.integral
    ((d.scalarCompensatedPath_measurable hT.le).comp hX.measurable)
    ((d.scalarCompensatedPath_measurable hT.le).comp hY.measurable)
    hX.compensated_adapted hY.compensated_adapted hW hQ hW2 t

end OriginalLSVCoefficientValues
end
end LSV
