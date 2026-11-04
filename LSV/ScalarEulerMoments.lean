import LSV.ScalarEulerChain

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem scalarEulerKernel_mean_increment (d : OriginalLSVCoefficientValues) (t h x : ℝ) :
    (∫ y,y-x ∂d.scalarEulerKernel t h x)= -h*d.scalarEulerVariance t h x/2 := by
  rw [d.scalarEulerKernel_apply]
  have hi : Integrable (fun y : ℝ=>y)
      (gaussianReal (x-h*d.scalarEulerVariance t h x/2)
        (Real.toNNReal (h*d.scalarEulerVariance t h x))) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  rw [integral_sub hi (integrable_const x)]
  simp only [integral_id_gaussianReal,integral_const]
  simp only [probReal_univ,one_smul]
  ring

/-- The variance is the original coefficient integrated over the cell. -/
theorem scalarEulerKernel_centered_second_moment (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (x : ℝ) :
    (∫ y,(y-(x-h*d.scalarEulerVariance t h x/2))^2 ∂d.scalarEulerKernel t h x)=
      h*d.scalarEulerVariance t h x := by
  have hb := d.scalarEulerVariance_bounds t h hh x
  rw [d.scalarEulerKernel_apply]
  have he := variance_fun_id_gaussianReal
    (μ:=x-h*d.scalarEulerVariance t h x/2)
    (v:=Real.toNNReal (h*d.scalarEulerVariance t h x))
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at he
  exact he.trans (Real.coe_toNNReal _ (mul_nonneg hh.le (d.amin_pos.le.trans hb.1)))

/-- The first two local characteristics are the cell integrals of the
original coefficient, with no sampling error in its time variable. -/
theorem scalarEulerKernel_integrated_characteristics (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (x : ℝ) :
    (∫ y,y-x ∂d.scalarEulerKernel t h x)=
      -(∫ s in Ioc t (t+h),extendedFactorDiffusion d.T d.amin d.a (s,x))/2 ∧
    (∫ y,(y-(x-h*d.scalarEulerVariance t h x/2))^2 ∂d.scalarEulerKernel t h x)=
      ∫ s in Ioc t (t+h),extendedFactorDiffusion d.T d.amin d.a (s,x) := by
  have he := scalarTimeAverage_mul (extendedFactorDiffusion d.T d.amin d.a) t h x hh.ne'
  change h*d.scalarEulerVariance t h x=_ at he
  constructor
  · rw [d.scalarEulerKernel_mean_increment,neg_mul,he]
  · rw [d.scalarEulerKernel_centered_second_moment t h hh x,he]

theorem scalarEulerKernel_exp_moment (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (x r : ℝ) :
    (∫ y,Real.exp (r*y) ∂d.scalarEulerKernel t h x)=
      Real.exp (r*x+(r^2-r)/2*(h*d.scalarEulerVariance t h x)) := by
  have hb := d.scalarEulerVariance_bounds t h hh x
  rw [d.scalarEulerKernel_apply]
  have he := congrFun (mgf_fun_id_gaussianReal
    (μ:=x-h*d.scalarEulerVariance t h x/2)
    (v:=Real.toNNReal (h*d.scalarEulerVariance t h x))) r
  change (∫ y,Real.exp (r*y) ∂gaussianReal _ _)=_ at he
  rw [Real.coe_toNNReal _ (mul_nonneg hh.le (d.amin_pos.le.trans hb.1))] at he
  convert he using 1 <;> congr 1 <;> ring

theorem scalarEulerKernel_exp_integrable (d : OriginalLSVCoefficientValues)
    (t h x r : ℝ) : Integrable (fun y=>Real.exp (r*y)) (d.scalarEulerKernel t h x) := by
  rw [d.scalarEulerKernel_apply]
  exact integrable_exp_mul_gaussianReal r

/-- The exponential price is preserved exactly by each Gaussian step. -/
theorem scalarEulerKernel_exp_identity (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (x : ℝ) :
    (∫ y,Real.exp y ∂d.scalarEulerKernel t h x)=Real.exp x := by
  simpa using d.scalarEulerKernel_exp_moment t h hh x 1

theorem scalarEulerKernel_exp_moment_bound (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (x r : ℝ) (hr : 1≤r) :
    (∫ y,Real.exp (r*y) ∂d.scalarEulerKernel t h x)≤
      Real.exp (r*x+(r^2-r)/2*(h*d.amax)) := by
  rw [d.scalarEulerKernel_exp_moment t h hh x r]
  apply Real.exp_le_exp.mpr
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (d.scalarEulerVariance_bounds t h hh x).2 hh.le)
    (by nlinarith)

end OriginalLSVCoefficientValues
end
end LSV
