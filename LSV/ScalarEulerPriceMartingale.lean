import LSV.ScalarEulerMoments
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Finite exponential moments propagate through the actual trajectory laws.
This assertion is separate from construction of the law, which needs no
initial moment. For a point initial law its premise is automatic. -/
theorem scalarEulerLaw_exp_integrable (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (r : ℝ) (hr : 1≤r)
    (hi₀ : Integrable (fun x=>Real.exp (r*x)) (μ₀ : Measure ℝ)) (n : ℕ) :
    Integrable (fun x=>Real.exp (r*x)) (d.scalarEulerLaw h μ₀ n : Measure ℝ) := by
  induction n with
  | zero => simpa only [d.scalarEulerLaw_zero] using hi₀
  | succ n ih =>
    rw [d.scalarEulerLaw_succ]
    apply (Measure.integrable_comp_iff (by fun_prop)).mpr
    constructor
    · exact ae_of_all _ (fun x=>d.scalarEulerKernel_exp_integrable _ h x r)
    · have he (x : ℝ) :
          (∫ y,‖Real.exp (r*y)‖ ∂d.scalarEulerKernel ((n:ℝ)*h) h x)=
            Real.exp (r*x+(r^2-r)/2*(h*d.scalarEulerVariance ((n:ℝ)*h) h x)) := by
        simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact d.scalarEulerKernel_exp_moment _ h hh x r
      simp_rw [he]
      have hm := d.scalarEulerVariance_measurable ((n:ℝ)*h) h
      apply Integrable.mono'
        (ih.const_mul (Real.exp ((r^2-r)/2*(h*d.amax)))) (by fun_prop)
      refine ae_of_all _ (fun x=>?_)
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hb := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (d.scalarEulerVariance_bounds ((n:ℝ)*h) h hh x).2 hh.le)
        (show 0≤(r^2-r)/2 by nlinarith)
      linarith

theorem scalarEulerTrajectory_exp_integrable (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ)
    (hi₀ : Integrable Real.exp (μ₀ : Measure ℝ)) (n : ℕ) :
    Integrable (fun z : ℕ → ℝ=>Real.exp (z n))
      (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) := by
  have hi := d.scalarEulerLaw_exp_integrable h hh μ₀ 1 le_rfl (by simpa using hi₀) n
  simp only [one_mul] at hi
  change Integrable Real.exp
    ((d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)).map (fun z=>z n)) at hi
  exact (integrable_map_measure (g:=Real.exp) (f:=fun z : ℕ → ℝ=>z n)
    Real.continuous_exp.measurable.aestronglyMeasurable
    (measurable_pi_apply n).aemeasurable).mp hi

/-- Actual conditional-expectation identity on the canonical path space. -/
theorem scalarEulerTrajectory_exp_condExp (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ)
    (hi₀ : Integrable Real.exp (μ₀ : Measure ℝ)) (n : ℕ) :
    condExp (piLE (X:=fun _ : ℕ=>ℝ) n)
      (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) (fun z=>Real.exp (z (n+1)))
      =ᵐ[(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))]
        (fun z=>Real.exp (z n)) := by
  rw [piLE_eq_comap_frestrictLe]
  have he := condExp_ae_eq_integral_condDistrib (measurable_frestrictLe n)
    (Y:=fun z : ℕ → ℝ=>z (n+1)) (measurable_pi_apply (n+1)).aemeasurable
    Real.continuous_exp.stronglyMeasurable
    (d.scalarEulerTrajectory_exp_integrable h hh μ₀ hi₀ (n+1))
  have hk := ae_of_ae_map (measurable_frestrictLe n).aemeasurable
    (d.scalarEulerTrajectoryLaw_condDistrib h μ₀ n)
  filter_upwards [he,hk] with z hz hzk
  rw [hz,hzk]
  exact d.scalarEulerKernel_exp_identity ((n:ℝ)*h) h hh (z n)

/-- A genuine discrete martingale for the actual constructed law. No
continuous diffusion, stochastic integral or limiting martingale is asserted. -/
theorem scalarEulerTrajectory_price_martingale (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ)
    (hi₀ : Integrable Real.exp (μ₀ : Measure ℝ)) :
    Martingale (fun n (z : ℕ → ℝ)=>Real.exp (z n)) (piLE (X:=fun _ : ℕ=>ℝ))
      (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) := by
  apply martingale_nat
  · intro n
    rw [piLE_eq_comap_frestrictLe]
    apply Measurable.stronglyMeasurable
    change Measurable[MeasurableSpace.pi.comap (frestrictLe (π:=fun _ : ℕ=>ℝ) n)]
      ((fun z : (i : Finset.Iic n) → ℝ=>Real.exp (z ⟨n,Finset.mem_Iic.mpr le_rfl⟩)) ∘
        frestrictLe (π:=fun _ : ℕ=>ℝ) n)
    exact (by fun_prop : Measurable (fun z : (i : Finset.Iic n) → ℝ=>
      Real.exp (z ⟨n,Finset.mem_Iic.mpr le_rfl⟩))).comp (comap_measurable _)
  · exact d.scalarEulerTrajectory_exp_integrable h hh μ₀ hi₀
  · intro n
    exact (d.scalarEulerTrajectory_exp_condExp h hh μ₀ hi₀ n).symm

theorem scalarEulerTrajectory_point_price_martingale (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (x₀ : ℝ) :
    Martingale (fun n (z : ℕ → ℝ)=>Real.exp (z n)) (piLE (X:=fun _ : ℕ=>ℝ))
      (d.scalarEulerTrajectoryLaw h ⟨Measure.dirac x₀,inferInstance⟩ : Measure (ℕ → ℝ)) := by
  apply d.scalarEulerTrajectory_price_martingale h hh
  change Integrable Real.exp (Measure.dirac x₀)
  exact integrable_dirac (a:=x₀) (f:=Real.exp) (by simp)

end OriginalLSVCoefficientValues
end
end LSV
