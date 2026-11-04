import LSV.PlanarGaussianTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem planarStandardGaussian_fst_memLp (p : ℝ≥0) :
    MemLp (fun g : ℝ × ℝ=>g.1) (p : ℝ≥0∞) planarStandardGaussian :=
  (memLp_id_gaussianReal p).comp_fst (gaussianReal 0 1)

theorem planarStandardGaussian_snd_memLp (p : ℝ≥0) :
    MemLp (fun g : ℝ × ℝ=>g.2) (p : ℝ≥0∞) planarStandardGaussian :=
  (memLp_id_gaussianReal p).comp_snd (gaussianReal 0 1)

theorem planarStandardGaussian_mean_fst :
    (∫ g : ℝ × ℝ,g.1 ∂planarStandardGaussian)=0 := by
  change (∫ g : ℝ × ℝ,(fun x : ℝ=>x) g.1
    ∂(gaussianReal 0 1).prod (gaussianReal 0 1))=0
  rw [integral_fun_fst (fun x : ℝ=>x),integral_id_gaussianReal,smul_zero]

theorem planarStandardGaussian_mean_snd :
    (∫ g : ℝ × ℝ,g.2 ∂planarStandardGaussian)=0 := by
  change (∫ g : ℝ × ℝ,(fun x : ℝ=>x) g.2
    ∂(gaussianReal 0 1).prod (gaussianReal 0 1))=0
  rw [integral_fun_snd (fun x : ℝ=>x),integral_id_gaussianReal,smul_zero]

private theorem standardGaussian_second :
    (∫ x : ℝ,x^2 ∂gaussianReal 0 1)=1 := by
  have h:=variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at h
  simpa using h

theorem planarStandardGaussian_second_fst :
    (∫ g : ℝ × ℝ,g.1^2 ∂planarStandardGaussian)=1 := by
  change (∫ g : ℝ × ℝ,(fun x : ℝ=>x^2) g.1
    ∂(gaussianReal 0 1).prod (gaussianReal 0 1))=1
  rw [integral_fun_fst (fun x : ℝ=>x^2),standardGaussian_second,probReal_univ,one_smul]

theorem planarStandardGaussian_second_snd :
    (∫ g : ℝ × ℝ,g.2^2 ∂planarStandardGaussian)=1 := by
  change (∫ g : ℝ × ℝ,(fun x : ℝ=>x^2) g.2
    ∂(gaussianReal 0 1).prod (gaussianReal 0 1))=1
  rw [integral_fun_snd (fun x : ℝ=>x^2),standardGaussian_second,probReal_univ,one_smul]

theorem planarStandardGaussian_cross :
    (∫ g : ℝ × ℝ,g.1*g.2 ∂planarStandardGaussian)=0 := by
  change (∫ g : ℝ × ℝ,(fun x : ℝ=>x) g.1*(fun y : ℝ=>y) g.2
    ∂(gaussianReal 0 1).prod (gaussianReal 0 1))=0
  rw [integral_prod_mul (fun x : ℝ=>x) (fun y : ℝ=>y),integral_id_gaussianReal,zero_mul]

theorem planarStandardGaussian_linear_memLp (a b : ℝ) (p : ℝ≥0) :
    MemLp (fun g : ℝ × ℝ=>a*g.1+b*g.2) (p : ℝ≥0∞) planarStandardGaussian :=
  ((planarStandardGaussian_fst_memLp p).const_mul a).add
    ((planarStandardGaussian_snd_memLp p).const_mul b)

theorem planarStandardGaussian_linear_mean (a b : ℝ) :
    (∫ g : ℝ × ℝ,a*g.1+b*g.2 ∂planarStandardGaussian)=0 := by
  rw [integral_add
    (((planarStandardGaussian_fst_memLp 1).integrable le_rfl).const_mul a)
    (((planarStandardGaussian_snd_memLp 1).integrable le_rfl).const_mul b),
    integral_const_mul,integral_const_mul,planarStandardGaussian_mean_fst,
    planarStandardGaussian_mean_snd]
  ring

/-- The covariance calculation uses the actual product innovation law. -/
theorem planarStandardGaussian_linear_cross (a b c d : ℝ) :
    (∫ g : ℝ × ℝ,(a*g.1+b*g.2)*(c*g.1+d*g.2)
      ∂planarStandardGaussian)=a*c+b*d := by
  have h1:= (planarStandardGaussian_fst_memLp 2).integrable_sq
  have h2:= (planarStandardGaussian_snd_memLp 2).integrable_sq
  have hx : MemLp (fun g : ℝ × ℝ=>g.1) (2 : ℝ≥0∞) planarStandardGaussian :=
    planarStandardGaussian_fst_memLp 2
  have hy : MemLp (fun g : ℝ × ℝ=>g.2) (2 : ℝ≥0∞) planarStandardGaussian :=
    planarStandardGaussian_snd_memLp 2
  have h12:=hx.integrable_mul hy
  change Integrable (fun g : ℝ × ℝ=>g.1*g.2) planarStandardGaussian at h12
  have he (g : ℝ × ℝ) :
      (a*g.1+b*g.2)*(c*g.1+d*g.2)=
        a*c*g.1^2+(a*d+b*c)*(g.1*g.2)+b*d*g.2^2 := by ring
  simp_rw [he]
  have hi := (h1.const_mul (a*c)).add (h12.const_mul (a*d+b*c))
  change Integrable (fun g : ℝ × ℝ=>a*c*g.1^2+(a*d+b*c)*(g.1*g.2))
    planarStandardGaussian at hi
  rw [integral_add hi
      (h2.const_mul (b*d)),
    integral_add (h1.const_mul (a*c)) (h12.const_mul (a*d+b*c))]
  simp only [integral_const_mul,planarStandardGaussian_second_fst,
    planarStandardGaussian_second_snd,planarStandardGaussian_cross]
  ring

namespace PlanarGaussianStep

theorem kernel_centered_integrable (d : PlanarGaussianStep) (z : ℝ × ℝ) :
    Integrable (fun y=>y.1-d.meanX z) (d.kernel z) ∧
    Integrable (fun y=>y.2-d.meanY z) (d.kernel z) := by
  constructor
  · rw [d.integrable_kernel_iff z _ (by fun_prop)]
    simpa [update] using
      (((planarStandardGaussian_fst_memLp 1).integrable le_rfl).const_mul (d.lowerXX z))
  · rw [d.integrable_kernel_iff z _ (by fun_prop)]
    have he (g : ℝ × ℝ) : (d.update z g).2-d.meanY z=
        d.lowerYX z*g.1+d.lowerYY z*g.2 := by simp only [update]; ring
    simp_rw [he]
    exact (planarStandardGaussian_linear_memLp _ _ 1).integrable le_rfl

theorem kernel_centered_means (d : PlanarGaussianStep) (z : ℝ × ℝ) :
    (∫ y,y.1-d.meanX z ∂d.kernel z)=0 ∧
    (∫ y,y.2-d.meanY z ∂d.kernel z)=0 := by
  constructor
  · rw [d.integral_kernel z _ (by fun_prop)]
    simp only [update,add_sub_cancel_left,integral_const_mul,
      planarStandardGaussian_mean_fst,mul_zero]
  · rw [d.integral_kernel z _ (by fun_prop)]
    have he (g : ℝ × ℝ) : (d.update z g).2-d.meanY z=
        d.lowerYX z*g.1+d.lowerYY z*g.2 := by simp only [update]; ring
    simp_rw [he]
    exact planarStandardGaussian_linear_mean _ _

/-- First characteristics relative to the current state. -/
theorem kernel_mean_increments (d : PlanarGaussianStep) (z : ℝ × ℝ) :
    (∫ y,y.1-z.1 ∂d.kernel z)=d.meanX z-z.1 ∧
    (∫ y,y.2-z.2 ∂d.kernel z)=d.meanY z-z.2 := by
  have hi:=d.kernel_centered_integrable z
  have hm:=d.kernel_centered_means z
  have hx (y : ℝ × ℝ) : y.1-z.1=(y.1-d.meanX z)+(d.meanX z-z.1) := by ring
  have hy (y : ℝ × ℝ) : y.2-z.2=(y.2-d.meanY z)+(d.meanY z-z.2) := by ring
  constructor
  · simp_rw [hx]
    rw [integral_add hi.1 (integrable_const _),hm.1,integral_const,probReal_univ,
      one_smul,zero_add]
  · simp_rw [hy]
    rw [integral_add hi.2 (integrable_const _),hm.2,integral_const,probReal_univ,
      one_smul,zero_add]

/-- All three quadratic functions used in the covariance identity are
integrable. No moment of the current-state distribution is used here. -/
theorem kernel_centered_quadratic_integrable (d : PlanarGaussianStep) (z : ℝ × ℝ) :
    Integrable (fun y=>(y.1-d.meanX z)^2) (d.kernel z) ∧
    Integrable (fun y=>(y.1-d.meanX z)*(y.2-d.meanY z)) (d.kernel z) ∧
    Integrable (fun y=>(y.2-d.meanY z)^2) (d.kernel z) := by
  have hx (g : ℝ × ℝ) : (d.update z g).1-d.meanX z=
      d.lowerXX z*g.1+0*g.2 := by simp [update]
  have hy (g : ℝ × ℝ) : (d.update z g).2-d.meanY z=
      d.lowerYX z*g.1+d.lowerYY z*g.2 := by simp only [update]; ring
  have hX : MemLp (fun g : ℝ × ℝ=>d.lowerXX z*g.1+0*g.2)
      (2 : ℝ≥0∞) planarStandardGaussian := planarStandardGaussian_linear_memLp _ _ 2
  have hY : MemLp (fun g : ℝ × ℝ=>d.lowerYX z*g.1+d.lowerYY z*g.2)
      (2 : ℝ≥0∞) planarStandardGaussian := planarStandardGaussian_linear_memLp _ _ 2
  refine ⟨?_,?_,?_⟩
  · rw [d.integrable_kernel_iff z _ (by fun_prop)]
    simp_rw [hx]
    exact hX.integrable_sq
  · rw [d.integrable_kernel_iff z _ (by fun_prop)]
    simp_rw [hx,hy]
    exact hX.integrable_mul hY
  · rw [d.integrable_kernel_iff z _ (by fun_prop)]
    simp_rw [hy]
    exact hY.integrable_sq

/-- Three entries of the actual centered covariance of one transition. -/
theorem kernel_centered_covariance (d : PlanarGaussianStep) (z : ℝ × ℝ) :
    (∫ y,(y.1-d.meanX z)^2 ∂d.kernel z)=(d.lowerXX z)^2 ∧
    (∫ y,(y.1-d.meanX z)*(y.2-d.meanY z) ∂d.kernel z)=
      d.lowerXX z*d.lowerYX z ∧
    (∫ y,(y.2-d.meanY z)^2 ∂d.kernel z)=
      (d.lowerYX z)^2+(d.lowerYY z)^2 := by
  have hx (g : ℝ × ℝ) : (d.update z g).1-d.meanX z=
      d.lowerXX z*g.1+0*g.2 := by simp [update]
  have hy (g : ℝ × ℝ) : (d.update z g).2-d.meanY z=
      d.lowerYX z*g.1+d.lowerYY z*g.2 := by simp only [update]; ring
  refine ⟨?_,?_,?_⟩
  · rw [d.integral_kernel z _ (by fun_prop)]
    simp_rw [hx,pow_two]
    simpa using planarStandardGaussian_linear_cross (d.lowerXX z) 0 (d.lowerXX z) 0
  · rw [d.integral_kernel z _ (by fun_prop)]
    simp_rw [hx,hy]
    simpa using planarStandardGaussian_linear_cross (d.lowerXX z) 0
      (d.lowerYX z) (d.lowerYY z)
  · rw [d.integral_kernel z _ (by fun_prop)]
    simp_rw [hy,pow_two]
    exact planarStandardGaussian_linear_cross (d.lowerYX z) (d.lowerYY z)
      (d.lowerYX z) (d.lowerYY z)

end PlanarGaussianStep
end
end LSV
