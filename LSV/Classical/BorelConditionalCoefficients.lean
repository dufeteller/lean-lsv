import LSV.BorelConditionalCoefficients
import LSV.Classical.RectangularFieldTransfer

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem limitConditionalMoment_measurable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Measurable (g.limitConditionalMoment L.density) := by
  have hcoord : Measurable (fun w : (ℝ × ℝ) × ℝ => (w.1.1,(w.1.2,w.2))) :=
    (measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hp : Measurable (g.limitAssociatedDensity L.density) := (Lp.stronglyMeasurable L.density).measurable.comp hcoord
  have hv : Measurable g.limitAssociatedVariance := hg.V.continuous.measurable.comp hcoord
  exact ((hv.mul hp).stronglyMeasurable.integral_prod_right').measurable.div g.continuous_q.measurable

/-- Completion only on the null exceptional denominator set. No positive
uniform lower bound and no regularisation parameter are introduced. -/
def positiveConditionalMoment (L : S.StrongDensityLimit) (tx : ℝ × ℝ) : ℝ :=
  if 0 < g.limitConditionalMoment L.density tx then g.limitConditionalMoment L.density tx else 1

theorem positiveConditionalMoment_positive (L : S.StrongDensityLimit) (tx : ℝ × ℝ) :
    0 < S.positiveConditionalMoment L tx := by
  unfold positiveConditionalMoment
  split_ifs with h
  · exact h
  · exact zero_lt_one

theorem positiveConditionalMoment_measurable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Measurable (S.positiveConditionalMoment L) := by
  have hm := S.limitConditionalMoment_measurable hg L
  exact hm.ite (measurableSet_lt measurable_const hm) measurable_const

theorem positiveConditionalMoment_eq_ae (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    S.positiveConditionalMoment L =ᵐ[activePriceMeasure g.T g.initial.Lx] g.limitConditionalMoment L.density := by
  have hp := S.limit_conditional_moment_positive hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  filter_upwards [hp] with tx ht
  exact if_pos ht

def rectangularEffectiveVariance (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.a (w.1,w.2.1)*g.timeV w/S.positiveConditionalMoment L (w.1,w.2.1)

theorem rectangularEffectiveVariance_measurable (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Measurable (S.rectangularEffectiveVariance L) := by
  have hc : Measurable (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.1)) := measurable_fst.prodMk measurable_snd.fst
  exact ((g.smooth_a.continuous.measurable.comp hc).mul hg.V.continuous.measurable).div
    ((S.positiveConditionalMoment_measurable hg L).comp hc)

theorem rectangularEffectiveVariance_positive (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) :
    0 < S.rectangularEffectiveVariance L w := by
  exact div_pos (mul_pos (g.positive_a w.1 w.2.1) ((g.coeff w.1).pV w.2))
    (S.positiveConditionalMoment_positive L (w.1,w.2.1))
end ClassicalSelectedFiniteDensitySequence
end
end LSV
