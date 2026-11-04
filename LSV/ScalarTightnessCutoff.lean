import LSV.ScalarCompactTestTimeControl
import LSV.LocalCoefficientMollification
import Mathlib.MeasureTheory.Measure.Tight

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The cutoff equals one on [-m-1,m+1], vanishes outside the interval
of twice that radius, and has no dependence on an approximating law. -/
def scalarTightnessCutoff (m : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (coefficientFactorCutoff m)
    (coefficientFactorCutoff m).continuous 1 (fun x => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (coefficientFactorCutoff m).nonneg] using
        (coefficientFactorCutoff m).le_one (x := x))

theorem scalarTightnessCutoff_bounds (m : ℕ) (x : ℝ) :
    0≤scalarTightnessCutoff m x ∧ scalarTightnessCutoff m x≤1 :=
  ⟨(coefficientFactorCutoff m).nonneg,(coefficientFactorCutoff m).le_one⟩

theorem scalarTightnessCutoff_zero (m : ℕ) (x : ℝ) (hx : 2*((m:ℝ)+1)≤|x|) :
    scalarTightnessCutoff m x=0 :=
  (coefficientFactorCutoff m).zero_of_le_dist (by simpa [coefficientFactorCutoff,Real.dist_eq] using hx)

theorem scalarTightnessCutoff_tendsto (x : ℝ) :
    Tendsto (fun m => scalarTightnessCutoff m x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x|)] with m hm
  symm
  apply (coefficientFactorCutoff m).one_of_mem_closedBall
  change dist x 0≤(m:ℝ)+1
  simpa only [dist_zero_right,Real.norm_eq_abs] using (by linarith : |x|≤(m:ℝ)+1)

/-- Mass of the original probability is exhausted without any moment
assumption: bounded convergence, not a polynomial Lyapunov function. -/
theorem scalarTightnessCutoff_integral_tendsto (μ : ProbabilityMeasure ℝ) :
    Tendsto (fun m => ∫ x, scalarTightnessCutoff m x ∂(μ : Measure ℝ)) atTop (𝓝 1) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := (μ : Measure ℝ))
    (fun _ => (1:ℝ)) (F := fun m x => scalarTightnessCutoff m x) (f := fun _ => (1:ℝ))
    (fun m => (scalarTightnessCutoff m).continuous.aestronglyMeasurable)
    (integrable_const _) (fun m => ae_of_all _ (fun x => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (scalarTightnessCutoff_bounds m x).1] using
        (scalarTightnessCutoff_bounds m x).2))
    (ae_of_all _ scalarTightnessCutoff_tendsto)
  simpa using ht

/-- Both derivative constants are chosen before the radius and the law. -/
theorem scalarTightnessCutoff_derivative_budgets :
    ∃ B₁ B₂ : ℝ, 0≤B₁ ∧ 0≤B₂ ∧ ∀ m x,
      |deriv (scalarTightnessCutoff m) x|≤B₁/((m:ℝ)+1) ∧
      |deriv (deriv (scalarTightnessCutoff m)) x|≤B₂/((m:ℝ)+1)^2 := by
  have hs : ContDiff ℝ ∞ (coefficientFactorCutoff 0) := (coefficientFactorCutoff 0).contDiff
  have hd : ContDiff ℝ ∞ (deriv (coefficientFactorCutoff 0)) := hs.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv (coefficientFactorCutoff 0))) := hd.deriv'
  obtain ⟨B₁,h₁⟩ := hd.continuous.bounded_above_of_compact_support
    (coefficientFactorCutoff 0).hasCompactSupport.deriv
  obtain ⟨B₂,h₂⟩ := hdd.continuous.bounded_above_of_compact_support
    (coefficientFactorCutoff 0).hasCompactSupport.deriv.deriv
  refine ⟨B₁,B₂,(norm_nonneg _).trans (h₁ 0),(norm_nonneg _).trans (h₂ 0),?_⟩
  intro m x
  change |deriv (coefficientFactorCutoff m) x|≤_ ∧
    |deriv (deriv (coefficientFactorCutoff m)) x|≤_
  constructor
  · rw [coefficientFactorCutoff_derivative,abs_div,abs_of_pos (by positivity : 0<(m:ℝ)+1)]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using h₁ (x/((m:ℝ)+1))) (by positivity)
  · rw [coefficientFactorCutoff_second_derivative,abs_div,abs_of_nonneg (sq_nonneg ((m:ℝ)+1))]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using h₂ (x/((m:ℝ)+1))) (sq_nonneg _)

def scalarCutoffTimeCost (amax T B₁ B₂ : ℝ) (m : ℕ) : ℝ :=
  amax/2*(B₂/((m:ℝ)+1)^2+B₁/((m:ℝ)+1))*T

theorem scalarCutoffTimeCost_tendsto (amax T B₁ B₂ : ℝ) :
    Tendsto (scalarCutoffTimeCost amax T B₁ B₂) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => (1:ℝ)/((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := (((h.pow 2).const_mul B₂).add (h.const_mul B₁)).const_mul (amax/2) |>.mul_const T
  change Tendsto (fun m : ℕ => amax/2*(B₂/((m:ℝ)+1)^2+B₁/((m:ℝ)+1))*T) atTop (𝓝 0)
  simpa [div_pow,div_eq_mul_inv] using ht

/-- Missing cutoff mass bounds the entire tail, with no density required. -/
theorem scalarTightnessCutoff_tail (μ : ProbabilityMeasure ℝ) (m : ℕ) :
    (μ : Measure ℝ) {x | 2*((m:ℝ)+1) < |x|}≤
      ENNReal.ofReal (1-∫ x, scalarTightnessCutoff m x ∂(μ : Measure ℝ)) := by
  have hi1 : Integrable (fun _ : ℝ => (1:ℝ)) (μ : Measure ℝ) := integrable_const 1
  have hif : Integrable (scalarTightnessCutoff m) (μ : Measure ℝ) :=
    (scalarTightnessCutoff m).integrable (μ : Measure ℝ)
  have hi : Integrable (fun x => 1-scalarTightnessCutoff m x) (μ : Measure ℝ) := hi1.sub hif
  have hb := hi.measure_le_integral
    (ae_of_all _ (fun x => sub_nonneg.mpr (scalarTightnessCutoff_bounds m x).2))
    (s := {x | 2*((m:ℝ)+1) < |x|}) (fun x hx => by
      rw [scalarTightnessCutoff_zero m x hx.le]; norm_num)
  rw [integral_sub hi1 hif] at hb
  simpa using hb

end
end LSV
