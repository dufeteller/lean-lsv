import LSV.ScalarMeasureMollification
import LSV.ContinuousDensityProbability
import LSV.ScalarWholeLineL2

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The actual smoothed probability law, with its exact Lebesgue density. -/
def scalarMollifiedProbability (n : ℕ) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨volume.withDensity (fun x => ENNReal.ofReal (scalarMollifiedLaw n μ x)),
    withDensity_probability volume _ (scalarMollifiedLaw_integrable_mass n μ).1
      (ae_of_all _ (scalarMollifiedLaw_nonnegative n μ)) (scalarMollifiedLaw_integrable_mass n μ).2⟩

theorem scalarMollifiedProbability_density (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    volume.withDensity (fun x => ENNReal.ofReal (scalarMollifiedLaw n μ x))=
      (scalarMollifiedProbability n μ : Measure ℝ) := rfl

def scalarMollifiedTest (n : ℕ) (φ : ℝ →ᵇ ℝ) (y : ℝ) : ℝ :=
  ∫ x,entropyScalarKernel n x*φ (x+y)

theorem scalarMollifiedTest_bound (n : ℕ) (φ : ℝ →ᵇ ℝ) (y : ℝ) :
    ‖scalarMollifiedTest n φ y‖≤‖φ‖ := by
  have hi : Integrable (fun x => entropyScalarKernel n x*‖φ‖) :=
    ((entropyScalarBump n).integrable_normed (μ := volume)).mul_const _
  have hm : AEStronglyMeasurable (fun x => entropyScalarKernel n x*φ (x+y)) volume :=
    ((entropyScalarKernel_smooth n).continuous.mul (φ.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  have hb (x : ℝ) : ‖entropyScalarKernel n x*φ (x+y)‖≤entropyScalarKernel n x*‖φ‖ := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (entropyScalarKernel_nonnegative n _)]
    exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (entropyScalarKernel_nonnegative n _)
  have hh := (norm_integral_le_integral_norm (f := fun x => entropyScalarKernel n x*φ (x+y))).trans
    (integral_mono_ae (hi.mono' hm (ae_of_all _ hb)).norm hi (ae_of_all _ hb))
  have hmass : (∫ x,entropyScalarKernel n x)=1 := (entropyScalarBump n).integral_normed
  simpa [scalarMollifiedTest,integral_mul_const,hmass] using hh

theorem scalarMollifiedTest_continuous (n : ℕ) (φ : ℝ →ᵇ ℝ) :
    Continuous (scalarMollifiedTest n φ) := by
  apply continuous_of_dominated (bound := fun x => entropyScalarKernel n x*‖φ‖)
  · intro y
    exact ((entropyScalarKernel_smooth n).continuous.mul
      (φ.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  · intro y
    exact ae_of_all _ (fun x => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (entropyScalarKernel_nonnegative n _)]
      exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (entropyScalarKernel_nonnegative n _))
  · exact ((entropyScalarBump n).integrable_normed (μ := volume)).mul_const _
  · exact ae_of_all _ (fun x => continuous_const.mul (φ.continuous.comp (continuous_const.add continuous_id)))

def scalarMollifiedTestBCF (n : ℕ) (φ : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (scalarMollifiedTest n φ)
    (scalarMollifiedTest_continuous n φ) ‖φ‖ (scalarMollifiedTest_bound n φ)

/-- Exact duality for smoothing. Integrability is obtained from kernel mass
and boundedness of the test, including for laws without first moments. -/
theorem scalarMollifiedProbability_pairing (n : ℕ) (μ : ProbabilityMeasure ℝ) (φ : ℝ →ᵇ ℝ) :
    (∫ x,φ x ∂(scalarMollifiedProbability n μ : Measure ℝ))=
      ∫ y,scalarMollifiedTestBCF n φ y ∂(μ : Measure ℝ) := by
  let K := entropyScalarKernel n
  have hKi : Integrable K := (entropyScalarBump n).integrable_normed
  have hmass : (∫ x,K x)=1 := (entropyScalarBump n).integral_normed
  let F := fun z : ℝ × ℝ => K (z.2-z.1)*φ z.2
  have hFm : StronglyMeasurable F :=
    (((entropyScalarKernel_smooth n).continuous.comp (continuous_snd.sub continuous_fst)).mul
      (φ.continuous.comp continuous_snd)).stronglyMeasurable
  have hslice (y : ℝ) : Integrable (fun x => K (x-y)*φ x) :=
    (hKi.comp_sub_right y).mul_bdd φ.continuous.aestronglyMeasurable (ae_of_all _ φ.norm_coe_le_norm)
  have hFi : Integrable F ((μ : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hslice,?_⟩
    apply (integrable_const ‖φ‖).mono'
      hFm.norm.integral_prod_right'.aestronglyMeasurable
    exact ae_of_all _ (fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      have hb (x : ℝ) : ‖F (y,x)‖≤K (x-y)*‖φ‖ := by
        change ‖K (x-y)*φ x‖≤_
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (entropyScalarKernel_nonnegative n _)]
        exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (entropyScalarKernel_nonnegative n _)
      have hh := integral_mono_ae (hslice y).norm ((hKi.comp_sub_right y).mul_const ‖φ‖) (ae_of_all _ hb)
      simpa [F,integral_mul_const,integral_sub_right_eq_self,hmass] using hh)
  rw [← scalarMollifiedProbability_density,
    integral_withDensity_ofReal _ _ (scalarMollifiedLaw_smooth n μ).continuous.measurable.aemeasurable
      (ae_of_all _ (scalarMollifiedLaw_nonnegative n μ))]
  calc
    _ = ∫ x,∫ y,K (x-y)*φ x ∂(μ : Measure ℝ) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        simp only [scalarMollifiedLaw,scalarMeasureConvolution,mul_one]
        rw [integral_mul_const])
    _ = ∫ y,(∫ x,K (x-y)*φ x) ∂(μ : Measure ℝ) := (integral_integral_swap hFi).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun y => by
        change (∫ x,K (x-y)*φ x)=∫ x,K x*φ (x+y)
        simpa only [sub_add_cancel] using
          (integral_sub_right_eq_self (fun x => K x*φ (x+y)) y))

/-- Spatial convolution is continuous for narrow convergence of the input
law. This supplies the time continuity required by the existing energy chain. -/
theorem scalarMollifiedProbability_continuous (n : ℕ) :
    Continuous (scalarMollifiedProbability n) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro φ
  simp_rw [scalarMollifiedProbability_pairing]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction (scalarMollifiedTestBCF n φ)

/-- For each fixed smoothing index all time-space L2 hypotheses follow
from mass one and the kernel bound. No density of the original curve is assumed.
This estimate is deliberately not claimed uniform in the smoothing index. -/
theorem scalarMollifiedLaw_spacetime_memLp_two
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (T : ℝ) (n : ℕ) :
    MemLp (fun z : ℝ × ℝ => scalarMollifiedLaw n (q z.1) z.2)
      2 ((volume.restrict (Ioc 0 T)).prod volume) := by
  let p := fun z : ℝ × ℝ => scalarMollifiedLaw n (q z.1) z.2
  have hp : Measurable p := scalarMollifiedLaw_joint_measurable q hq n
  obtain ⟨C,hC,hbound⟩ := scalarMollifiedLaw_uniform_bound n
  have hs (t : ℝ) : Integrable (fun x => p (t,x)^2) ∧ (∫ x,p (t,x)^2)≤C :=
    probability_density_square_bound _ (scalarMollifiedLaw_smooth n (q t)).continuous.measurable
      (scalarMollifiedLaw_nonnegative n (q t)) (scalarMollifiedLaw_integrable_mass n (q t)).1
      (scalarMollifiedLaw_integrable_mass n (q t)).2 C (ae_of_all _ (hbound (q t)))
  apply (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hp.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun t => (hs t).1),?_⟩
  apply (integrable_const C).mono'
    ((hp.pow_const 2).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
  exact ae_of_all _ (fun t => by
    change ‖∫ x,‖p (t,x)^2‖‖≤C
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (p (t,_)))]
    rw [abs_of_nonneg (integral_nonneg (fun x => sq_nonneg (p (t,x))))]
    exact (hs t).2)

end
end LSV
