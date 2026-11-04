import LSV.PlanarGaussianMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem planarStandardGaussian_exp_linear_integrable (a b c : ℝ) :
    Integrable (fun g : ℝ × ℝ=>Real.exp (c+a*g.1+b*g.2)) planarStandardGaussian := by
  have hi:=(integrable_exp_mul_gaussianReal (μ:=0) (v:=1) a).mul_prod
    (integrable_exp_mul_gaussianReal (μ:=0) (v:=1) b)
  have he (g : ℝ × ℝ) : Real.exp (c+a*g.1+b*g.2)=
      Real.exp c*(Real.exp (a*g.1)*Real.exp (b*g.2)) := by
    rw [Real.exp_add,Real.exp_add]
    ring
  simp_rw [he]
  exact hi.const_mul (Real.exp c)

theorem planarStandardGaussian_exp_linear (a b c : ℝ) :
    (∫g : ℝ × ℝ,Real.exp (c+a*g.1+b*g.2) ∂planarStandardGaussian)=
      Real.exp (c+(a^2+b^2)/2) := by
  have he (g : ℝ × ℝ) : Real.exp (c+a*g.1+b*g.2)=
      Real.exp c*(Real.exp (a*g.1)*Real.exp (b*g.2)) := by
    rw [Real.exp_add,Real.exp_add]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  change Real.exp c*(∫g : ℝ × ℝ,Real.exp (a*g.1)*Real.exp (b*g.2)
    ∂(gaussianReal 0 1).prod (gaussianReal 0 1))=_
  rw [integral_prod_mul (fun x : ℝ=>Real.exp (a*x)) (fun y : ℝ=>Real.exp (b*y))]
  have ha:=congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=1)) a
  have hb:=congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=1)) b
  change (∫x : ℝ,Real.exp (a*x) ∂gaussianReal 0 1)=_ at ha
  change (∫x : ℝ,Real.exp (b*x) ∂gaussianReal 0 1)=_ at hb
  rw [ha,hb,←Real.exp_add,←Real.exp_add]
  congr 1
  norm_num
  ring

namespace PlanarGaussianStep

/-- Full one-step exponential transform in any direction. It is computed
from the two independent innovations, not assumed from a Gaussian label. -/
theorem kernel_projection_exp_integrable (d : PlanarGaussianStep)
    (z v : ℝ × ℝ) (r : ℝ) :
    Integrable (fun y=>Real.exp (r*(v.1*(y.1-z.1)+v.2*(y.2-z.2)))) (d.kernel z) := by
  rw [d.integrable_kernel_iff z _ (by fun_prop)]
  have he (g : ℝ × ℝ) :
      r*(v.1*((d.update z g).1-z.1)+v.2*((d.update z g).2-z.2))=
      r*(v.1*(d.meanX z-z.1)+v.2*(d.meanY z-z.2))+
        (r*(v.1*d.lowerXX z+v.2*d.lowerYX z))*g.1+(r*v.2*d.lowerYY z)*g.2 := by
    dsimp [update]
    ring
  simp_rw [he]
  exact planarStandardGaussian_exp_linear_integrable _ _ _

theorem kernel_projection_exp (d : PlanarGaussianStep) (z v : ℝ × ℝ) (r : ℝ) :
    (∫y,Real.exp (r*(v.1*(y.1-z.1)+v.2*(y.2-z.2))) ∂d.kernel z)=
      Real.exp (r*(v.1*(d.meanX z-z.1)+v.2*(d.meanY z-z.2))+
        r^2*((v.1*d.lowerXX z+v.2*d.lowerYX z)^2+(v.2*d.lowerYY z)^2)/2) := by
  rw [d.integral_kernel z _ (by fun_prop)]
  have he (g : ℝ × ℝ) :
      r*(v.1*((d.update z g).1-z.1)+v.2*((d.update z g).2-z.2))=
      r*(v.1*(d.meanX z-z.1)+v.2*(d.meanY z-z.2))+
        (r*(v.1*d.lowerXX z+v.2*d.lowerYX z))*g.1+(r*v.2*d.lowerYY z)*g.2 := by
    dsimp [update]
    ring
  simp_rw [he]
  rw [planarStandardGaussian_exp_linear]
  congr 1
  ring

end PlanarGaussianStep
end
end LSV
