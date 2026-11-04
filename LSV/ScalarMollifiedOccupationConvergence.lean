import LSV.ScalarMeasureUniformL2
import LSV.ScalarPathOccupation

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction CompactlySupported
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarMollifiedTest_eq_entropyScalarMollify (n : ℕ) (φ : ℝ →ᵇ ℝ) (x : ℝ) :
    scalarMollifiedTest n φ x=entropyScalarMollify n φ x := by
  change (∫ y,entropyScalarKernel n y*φ (y+x))=∫ y,entropyScalarKernel n y*φ (x-y)
  rw [← integral_neg_eq_self (fun y => entropyScalarKernel n y*φ (y+x)) volume]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    dsimp only
    rw [show entropyScalarKernel n (-y)=entropyScalarKernel n y from
      (entropyScalarBump n).normed_neg (μ := volume) y]
    congr 1
    congr 1
    ring)

/-- Approximation of a bounded continuous test is proved from the actual
shrinking supports of the normalized kernels. -/
theorem scalarMollifiedTest_tendsto (φ : ℝ →ᵇ ℝ) (x : ℝ) :
    Tendsto (fun n => scalarMollifiedTest n φ x) atTop (𝓝 (φ x)) := by
  simp_rw [scalarMollifiedTest_eq_entropyScalarMollify]
  exact ContDiffBump.convolution_tendsto_right_of_continuous
    (φ := entropyScalarBump) (μ := volume)
    (show Tendsto (fun n => (entropyScalarBump n).rOut) atTop (𝓝 (0:ℝ)) from
      tendsto_one_div_add_atTop_nhds_zero_nat) φ.continuous x

/-- Narrow convergence of the explicit smooth probabilities to any original
probability, including atomic laws and laws with no finite moments. -/
theorem scalarMollifiedProbability_tendsto (μ : ProbabilityMeasure ℝ) :
    Tendsto (fun n => scalarMollifiedProbability n μ) atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  simp_rw [scalarMollifiedProbability_pairing]
  apply tendsto_integral_of_dominated_convergence (bound := fun _ => ‖φ‖)
  · intro n
    exact (scalarMollifiedTestBCF n φ).continuous.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ (scalarMollifiedTest_bound n φ)
  · exact ae_of_all _ (scalarMollifiedTest_tendsto φ)

theorem scalarMollifiedLaw_spacetime_integrable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (T : ℝ) (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => scalarMollifiedLaw n (q z.1) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  have hh := scalar_density_flux_spacetime_L1 (fun _ => 1)
    (fun z => scalarMollifiedLaw n (q z.1) z.2) T 1 measurable_const
    (scalarMollifiedLaw_joint_measurable q hq n)
    (fun z => scalarMollifiedLaw_nonnegative n (q z.1) z.2)
    (fun _ _ _ => by norm_num) (fun s _ => scalarMollifiedLaw_integrable_mass n (q s))
  simpa only [one_mul] using hh

/-- The original occupation integral is an integral of the genuine laws,
with the measurability and integrability requirements discharged. -/
theorem scalarCurveOccupation_integral_bounded
    (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (F : ℝ × ℝ →ᵇ ℝ) :
    (∫ z,F z ∂scalarCurveOccupation T q hq)=
      ∫ s in Ioc 0 T,∫ x,F (s,x) ∂(q s : Measure ℝ) := by
  have hi : Integrable F (scalarCurveOccupation T q hq) := F.integrable _
  exact Measure.integral_compProd hi

/-- Pairing the actual smoothed occupation density agrees with pairing the
smoothed probability curve, including for general bounded continuous tests. -/
theorem scalarMollifiedOccupation_pairing
    (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (n : ℕ) (F : ℝ × ℝ →ᵇ ℝ) :
    (∫ z : ℝ × ℝ,scalarMollifiedLaw n (q z.1) z.2*F z
      ∂((volume.restrict (Ioc 0 T)).prod volume))=
      ∫ s in Ioc 0 T,∫ x,F (s,x) ∂(scalarMollifiedProbability n (q s) : Measure ℝ) := by
  have hi : Integrable (fun z : ℝ × ℝ => scalarMollifiedLaw n (q z.1) z.2*F z)
      ((volume.restrict (Ioc 0 T)).prod volume) :=
    (scalarMollifiedLaw_spacetime_integrable q hq T n).mul_bdd F.continuous.aestronglyMeasurable
      (ae_of_all _ F.norm_coe_le_norm)
  rw [integral_prod _ hi]
  apply integral_congr_ae
  exact ae_of_all _ (fun s => by
    dsimp only
    rw [← scalarMollifiedProbability_density,integral_withDensity_ofReal _ _
      (scalarMollifiedLaw_smooth n (q s)).continuous.measurable.aemeasurable
      (ae_of_all _ (scalarMollifiedLaw_nonnegative n (q s)))])

/-- Occupation convergence is derived by two dominated-convergence arguments:
first in each original law, then in time. Both bounds use only unit mass.
No density or moment assumption on the original curve is used. -/
theorem scalar_mollified_occupation_bcf_tendsto
    (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (F : ℝ × ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ z : ℝ × ℝ,scalarMollifiedLaw n (q z.1) z.2*F z
      ∂((volume.restrict (Ioc 0 T)).prod volume)) atTop
      (𝓝 (∫ z,F z ∂scalarCurveOccupation T q hq)) := by
  simp_rw [scalarMollifiedOccupation_pairing T q hq]
  rw [scalarCurveOccupation_integral_bounded T q hq F]
  apply tendsto_integral_of_dominated_convergence (bound := fun _ => ‖F‖)
  · intro n
    exact (scalar_narrow_pairing_measurable (fun s => scalarMollifiedProbability n (q s))
      ((scalarMollifiedProbability_continuous n).comp hq) F F.continuous.measurable).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ (fun s => by
      have hh := norm_integral_le_of_norm_le_const (μ := (scalarMollifiedProbability n (q s) : Measure ℝ))
        (f := fun x => F (s,x)) (ae_of_all _ (fun x => F.norm_coe_le_norm (s,x)))
      simpa using hh)
  · exact ae_of_all _ (fun s => by
      let φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => F (s,x)) (F.continuous.comp (continuous_const.prodMk continuous_id))
        ‖F‖ (fun x => F.norm_coe_le_norm (s,x))
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
        (scalarMollifiedProbability_tendsto (q s))) φ)

/-- Compact-test interface for the measure-to-L2-density construction. -/
theorem scalar_mollified_occupation_test_tendsto
    (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (φ : C_c(ℝ × ℝ,ℝ)) :
    Tendsto (fun n => ∫ z : ℝ × ℝ,scalarMollifiedLaw n (q z.1) z.2*φ z
      ∂((volume.restrict (Ioc 0 T)).prod volume)) atTop
      (𝓝 (∫ z,φ z ∂scalarCurveOccupation T q hq)) :=
  scalar_mollified_occupation_bcf_tendsto T q hq φ.toBoundedContinuousFunction

end
end LSV
