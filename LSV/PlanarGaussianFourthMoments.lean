import LSV.PlanarGaussianMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- A fixed finite Gaussian fourth-moment budget, independent of every
step, covariance and initial law. Optimality of this constant is not needed. -/
def planarGaussianFourthConstant : ℝ :=
  8*(1+∫x : ℝ,x^4 ∂gaussianReal 0 1)

theorem planarGaussianFourthConstant_pos : 0<planarGaussianFourthConstant := by
  have hh : 0≤∫x : ℝ,x^4 ∂gaussianReal 0 1:=integral_nonneg (fun x=>by positivity)
  unfold planarGaussianFourthConstant
  linarith

theorem planarStandardGaussian_linear_fourth_integrable (a b : ℝ) :
    Integrable (fun g : ℝ×ℝ=>(a*g.1+b*g.2)^4) planarStandardGaussian := by
  have hh : MemLp (fun g : ℝ×ℝ=>a*g.1+b*g.2) (4 : ℝ≥0∞) planarStandardGaussian:=
    planarStandardGaussian_linear_memLp a b 4
  simpa only [Real.norm_eq_abs,(by decide : Even (4:ℕ)).pow_abs] using
    hh.integrable_norm_pow (by norm_num : (4:ℕ)≠0)

/-- Every linear combination of the actual independent innovations has a
fourth moment controlled by the square of its variance. -/
theorem planarStandardGaussian_linear_fourth_bound (a b : ℝ) :
    (∫g : ℝ×ℝ,(a*g.1+b*g.2)^4 ∂planarStandardGaussian)≤
      planarGaussianFourthConstant*(a^2+b^2)^2 := by
  have h1 : Integrable (fun g : ℝ×ℝ=>g.1^4) planarStandardGaussian:=by
    simpa using planarStandardGaussian_linear_fourth_integrable 1 0
  have h2 : Integrable (fun g : ℝ×ℝ=>g.2^4) planarStandardGaussian:=by
    simpa using planarStandardGaussian_linear_fourth_integrable 0 1
  have hG : 0≤∫x : ℝ,x^4 ∂gaussianReal 0 1:=integral_nonneg (fun x=>by positivity)
  have hm1 : (∫g : ℝ×ℝ,g.1^4 ∂planarStandardGaussian)=(∫x : ℝ,x^4 ∂gaussianReal 0 1):=by
    change (∫g : ℝ×ℝ,(fun x : ℝ=>x^4) g.1 ∂(gaussianReal 0 1).prod (gaussianReal 0 1))=_
    rw [integral_fun_fst (fun x : ℝ=>x^4)]; simp only [probReal_univ,one_smul]
  have hm2 : (∫g : ℝ×ℝ,g.2^4 ∂planarStandardGaussian)=(∫x : ℝ,x^4 ∂gaussianReal 0 1):=by
    change (∫g : ℝ×ℝ,(fun x : ℝ=>x^4) g.2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1))=_
    rw [integral_fun_snd (fun x : ℝ=>x^4)]; simp only [probReal_univ,one_smul]
  have hbound (g : ℝ×ℝ) : (a*g.1+b*g.2)^4≤8*(a^4*g.1^4+b^4*g.2^4):=by
    have hh:=(by decide : Even (4:ℕ)).add_pow_le (a:=a*g.1) (b:=b*g.2)
    norm_num [mul_pow] at hh
    exact hh
  have hi:Integrable (fun g : ℝ×ℝ=>8*(a^4*g.1^4+b^4*g.2^4)) planarStandardGaussian:=
    ((h1.const_mul (a^4)).add (h2.const_mul (b^4))).const_mul 8
  have hh:=integral_mono (planarStandardGaussian_linear_fourth_integrable a b) hi hbound
  rw [integral_const_mul,integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul,integral_const_mul,hm1,hm2] at hh
  have hab : a^4+b^4≤(a^2+b^2)^2:=by nlinarith [sq_nonneg (a*b)]
  have hmul:=mul_le_mul_of_nonneg_left hab hG
  unfold planarGaussianFourthConstant
  nlinarith [sq_nonneg (a^2+b^2)]

namespace PlanarGaussianStep

def centeredProjection (d : PlanarGaussianStep) (v z y : ℝ×ℝ) : ℝ :=
  v.1*(y.1-d.meanX z)+v.2*(y.2-d.meanY z)

def projectedVariance (d : PlanarGaussianStep) (v z : ℝ×ℝ) : ℝ :=
  (v.1*d.lowerXX z+v.2*d.lowerYX z)^2+(v.2*d.lowerYY z)^2

theorem centeredProjection_update (d : PlanarGaussianStep) (v z g : ℝ×ℝ) :
    d.centeredProjection v z (d.update z g)=
      (v.1*d.lowerXX z+v.2*d.lowerYX z)*g.1+(v.2*d.lowerYY z)*g.2 := by
  simp only [centeredProjection,update]
  ring

theorem centeredProjection_measurable (d : PlanarGaussianStep) (v : ℝ×ℝ) :
    Measurable (fun zy : (ℝ×ℝ)×(ℝ×ℝ)=>d.centeredProjection v zy.1 zy.2) := by
  have hx:=d.meanX_measurable
  have hy:=d.meanY_measurable
  unfold centeredProjection
  fun_prop

theorem projectedVariance_measurable (d : PlanarGaussianStep) (v : ℝ×ℝ) :
    Measurable (d.projectedVariance v) := by
  have hx:=d.lowerXX_measurable
  have hy:=d.lowerYX_measurable
  have hz:=d.lowerYY_measurable
  unfold projectedVariance
  fun_prop

theorem projectedVariance_nonneg (d : PlanarGaussianStep) (v z : ℝ×ℝ) :
    0≤d.projectedVariance v z := by unfold projectedVariance; positivity

theorem kernel_projection_memLp (d : PlanarGaussianStep) (v z : ℝ×ℝ) (p : ℝ≥0) :
    MemLp (d.centeredProjection v z) (p:ℝ≥0∞) (d.kernel z) := by
  rw [d.kernel_apply]
  rw [memLp_map_measure_iff (by
    have hh:=d.centeredProjection_measurable v
    exact (hh.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (d.update_measurable_right z).aemeasurable]
  change MemLp (fun g=>d.centeredProjection v z (d.update z g)) _ _
  simp_rw [d.centeredProjection_update]
  exact planarStandardGaussian_linear_memLp
      (v.1*d.lowerXX z+v.2*d.lowerYX z) (v.2*d.lowerYY z) p

theorem kernel_projection_mean (d : PlanarGaussianStep) (v z : ℝ×ℝ) :
    (∫y,d.centeredProjection v z y ∂d.kernel z)=0 := by
  rw [d.integral_kernel z _ (by
    exact (d.centeredProjection_measurable v).comp (measurable_const.prodMk measurable_id))]
  simp_rw [d.centeredProjection_update]
  exact planarStandardGaussian_linear_mean _ _

theorem kernel_projection_second (d : PlanarGaussianStep) (v z : ℝ×ℝ) :
    (∫y,(d.centeredProjection v z y)^2 ∂d.kernel z)=d.projectedVariance v z := by
  rw [d.integral_kernel z _ (by
    exact ((d.centeredProjection_measurable v).comp (measurable_const.prodMk measurable_id)).pow_const 2)]
  simp_rw [d.centeredProjection_update,projectedVariance,pow_two]
  exact planarStandardGaussian_linear_cross _ _ _ _

theorem kernel_projection_fourth_integrable (d : PlanarGaussianStep) (v z : ℝ×ℝ) :
    Integrable (fun y=>(d.centeredProjection v z y)^4) (d.kernel z) := by
  rw [d.integrable_kernel_iff z _ (by
    exact ((d.centeredProjection_measurable v).comp (measurable_const.prodMk measurable_id)).pow_const 4)]
  simp_rw [d.centeredProjection_update]
  exact planarStandardGaussian_linear_fourth_integrable _ _

theorem kernel_projection_fourth_bound (d : PlanarGaussianStep) (v z : ℝ×ℝ) :
    (∫y,(d.centeredProjection v z y)^4 ∂d.kernel z)≤
      planarGaussianFourthConstant*(d.projectedVariance v z)^2 := by
  rw [d.integral_kernel z _ (by
    exact ((d.centeredProjection_measurable v).comp (measurable_const.prodMk measurable_id)).pow_const 4)]
  simp_rw [d.centeredProjection_update]
  exact planarStandardGaussian_linear_fourth_bound _ _

end PlanarGaussianStep
end
end LSV
