import LSV.PlanarGaussianKilledLaw
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- Nonnegative bounded continuous tests determine finite-measure order
on a second-countable metric state space. -/
theorem finite_measure_le_of_bounded_nonnegative_tests
    {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : Y →ᵇ ℝ≥0, (∫⁻ y, f y ∂μ) ≤ ∫⁻ y, f y ∂ν) : μ ≤ ν := by
  have hclosed (F : Set Y) (hF : IsClosed F) : μ F ≤ ν F :=
    le_of_tendsto_of_tendsto'
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ)
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ν) (fun n => h (hF.apprSeq n))
  apply Measure.le_iff.mpr
  intro A hA
  rw [(Measure.WeaklyRegular.innerRegular_measurable (μ := μ)).measure_eq_iSup ⟨hA,measure_ne_top μ A⟩]
  exact iSup_le (fun F => iSup_le (fun hFA => iSup_le (fun hF =>
    (hclosed F hF).trans (measure_mono hFA))))

/-- A bound on the actual positive excess gives the corresponding bound
for every nonnegative bounded test. -/
theorem bounded_lintegral_le_of_positive_excess
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : Y →ᵇ ℝ≥0) (δ : ℝ≥0∞) (hδ : (μ-ν) univ ≤ δ) :
    (∫⁻ y, f y ∂μ) ≤ (∫⁻ y, f y ∂ν) + (nndist f 0 : ℝ≥0∞)*δ := by
  have hd : μ ≤ ν+(μ-ν) := by
    have hh : μ ≤ (μ-ν)+ν := Measure.sub_le_iff_le_add.mp le_rfl
    simpa only [add_comm] using hh
  calc
    _ ≤ ∫⁻ y, f y ∂(ν+(μ-ν)) := lintegral_mono' hd le_rfl
    _ = (∫⁻ y, f y ∂ν)+(∫⁻ y, f y ∂(μ-ν)) := lintegral_add_measure _ _ _
    _ ≤ (∫⁻ y, f y ∂ν)+(nndist f 0 : ℝ≥0∞)*(μ-ν) univ := by
      apply add_le_add le_rfl
      calc
        _ ≤ ∫⁻ y, (nndist f 0 : ℝ≥0∞) ∂(μ-ν) := by
          apply lintegral_mono
          intro y
          exact ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f y)
        _ = _ := by simp
    _ ≤ _ := by gcongr

/-- Portmanteau for a living marginal: an open survival event gives the
correct lower bound in the limit, without a zero-boundary-probability
assumption and without convergence of the entire killed law. -/
theorem open_survival_measure_le_liminf
    {Ω Y : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : ProbabilityMeasure Ω) (Pn : ℕ → ProbabilityMeasure Ω)
    (hP : Tendsto Pn atTop (𝓝 P))
    (S : Set Ω) (hS : IsOpen S) (e : Ω → Y) (he : Continuous e)
    (A : Set Y) (hA : IsOpen A) :
    ((P : Measure Ω).restrict S).map e A ≤
      liminf (fun n => ((Pn n : Measure Ω).restrict S).map e A) atTop := by
  simp only [Measure.map_apply he.measurable hA.measurableSet,
    Measure.restrict_apply (he.measurable hA.measurableSet)]
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP
    ((hA.preimage he).inter hS)

/-- Continuous-time killed-law domination is derived from a concrete
vanishing positive-excess budget. The remaining analytic hypothesis is
visible: the discrete positive defects must actually tend to zero. No
comparison of the limiting killed law is assumed. -/
theorem open_survival_law_domination_of_positive_defects
    {Ω Y : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : ProbabilityMeasure Ω) (Pn : ℕ → ProbabilityMeasure Ω)
    (hP : Tendsto Pn atTop (𝓝 P))
    (q : ProbabilityMeasure Y) (qn : ℕ → ProbabilityMeasure Y)
    (hq : Tendsto qn atTop (𝓝 q))
    (S : Set Ω) (hS : IsOpen S) (e : Ω → Y) (he : Continuous e)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (hdef : ∀ n, (((Pn n : Measure Ω).restrict S).map e-(qn n : Measure Y)) univ ≤ δ n) :
    ((P : Measure Ω).restrict S).map e ≤ (q : Measure Y) := by
  let ν := ((P : Measure Ω).restrict S).map e
  let νn := fun n => ((Pn n : Measure Ω).restrict S).map e
  apply finite_measure_le_of_bounded_nonnegative_tests ν (q : Measure Y)
  intro f
  have hlower : (∫⁻ y, f y ∂ν) ≤ liminf (fun n => ∫⁻ y, f y ∂νn n) atTop := by
    have hh := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μ := ν) (μs := νn) (f := fun y => (f y : ℝ))
      (NNReal.continuous_coe.comp f.continuous) (fun y => (f y).coe_nonneg)
      (fun A hA => open_survival_measure_le_liminf P Pn hP S hS e he A hA)
    simpa only [ENNReal.ofReal_coe_nnreal] using hh
  have htest := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hq f
  have herror : Tendsto (fun n => (nndist f 0 : ℝ≥0∞)*δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hδ (Or.inr ENNReal.coe_ne_top)
  have hupper : ∀ n, (∫⁻ y, f y ∂νn n) ≤
      (∫⁻ y, f y ∂(qn n : Measure Y))+(nndist f 0 : ℝ≥0∞)*δ n :=
    fun n => bounded_lintegral_le_of_positive_excess (νn n) (qn n : Measure Y) f (δ n) (hdef n)
  exact hlower.trans ((liminf_le_liminf (Eventually.of_forall hupper)).trans_eq
    (by simpa only [add_zero] using (htest.add herror).liminf_eq))

end
end LSV
