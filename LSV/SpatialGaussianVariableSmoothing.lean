import LSV.SpatialGaussianCovarianceSmoothing

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem spatialGaussianKernel_joint_measurable :
    Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialGaussianKernel w.1 w.2) := by
  unfold spatialGaussianKernel gaussianHeatKernel
  fun_prop

/-- A Borel variance may depend on time. Measurability does not rely on
continuity of the original coefficient or on a bound for its weights. -/
theorem spatialGaussianLawWeight_variable_measurable
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (V : ℝ→ℝ) (hV : Measurable V)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f) :
    Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialGaussianLawWeight (q w.1) (V w.1)
      (fun y=>f (w.1,y)) w.2) := by
  have hm : Measurable (fun w : (ℝ×(ℝ×ℝ))×(ℝ×ℝ)=>
      spatialGaussianKernel (V w.1.1) (w.1.2-w.2)*f (w.1.1,w.2)):=
    (spatialGaussianKernel_joint_measurable.comp
      ((hV.comp measurable_fst.fst).prodMk (measurable_fst.snd.sub measurable_snd))).mul
      (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ:=narrowContinuousKernel (fun w : ℝ×(ℝ×ℝ)=>q w.1) (hq.comp continuous_fst))).measurable

end
end LSV
