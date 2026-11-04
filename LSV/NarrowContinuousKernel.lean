import LSV.PeriodicProbabilityCurveExistence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Narrow continuity supplies measurability of ALL Borel evaluations.
Measurability into the Giry space is derived, not assumed. -/
theorem narrowContinuous_evaluation_measurable {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    (μ : X → ProbabilityMeasure Y) (hμ : Continuous μ) (s : Set Y) (hs : MeasurableSet s) :
    Measurable (fun x => (μ x : Measure Y) s) := by
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro x
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ.continuousAt.tendsto hU
  | compl s hs ih =>
    have he : (fun x => (μ x : Measure Y) sᶜ)=(fun x => 1-(μ x : Measure Y) s) := by
      funext x
      exact (measure_compl hs (measure_lt_top (μ x : Measure Y) s).ne).trans (by rw [measure_univ])
    rw [he]
    exact measurable_const.sub ih
  | iUnion f hd hf ih =>
    have he : (fun x => (μ x : Measure Y) (⋃ i, f i))=(fun x => ∑' i, (μ x : Measure Y) (f i)) := by
      funext x
      exact measure_iUnion hd hf
    rw [he]
    exact Measurable.ennreal_tsum ih

theorem narrowContinuous_toMeasure_measurable {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    (μ : X → ProbabilityMeasure Y) (hμ : Continuous μ) :
    Measurable (fun x => (μ x : Measure Y)) :=
  Measure.measurable_of_measurable_coe _ (fun s hs => narrowContinuous_evaluation_measurable μ hμ s hs)

def narrowContinuousKernel {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    (μ : X → ProbabilityMeasure Y) (hμ : Continuous μ) : Kernel X Y :=
  ⟨fun x => (μ x : Measure Y),narrowContinuous_toMeasure_measurable μ hμ⟩

instance narrowContinuousKernel_markov {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    (μ : X → ProbabilityMeasure Y) (hμ : Continuous μ) : IsMarkovKernel (narrowContinuousKernel μ hμ) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (μ x : Measure Y))⟩
end
end LSV
