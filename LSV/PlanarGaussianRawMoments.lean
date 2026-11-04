import LSV.PlanarEulerCharacteristics

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

private theorem integrable_shifted_product {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω→ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x=>f x*g x) μ) (a b : ℝ) :
    Integrable (fun x=>(f x+a)*(g x+b)) μ := by
  have hi := ((hfg.add (hf.mul_const b)).add (hg.const_mul a)).add
    (integrable_const (a*b))
  convert hi using 1
  ext x
  simp only [Pi.add_apply]
  ring

private theorem integral_shifted_product {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω→ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x=>f x*g x) μ) (a b : ℝ) :
    (∫x,(f x+a)*(g x+b) ∂μ)=
      (∫x,f x*g x ∂μ)+(∫x,f x ∂μ)*b+a*(∫x,g x ∂μ)+a*b := by
  have he (x : Ω) : (f x+a)*(g x+b)=f x*g x+f x*b+a*g x+a*b := by ring
  simp_rw [he]
  have h₁ : Integrable (fun x=>f x*g x+f x*b) μ := hfg.add (hf.mul_const b)
  have h₂ : Integrable (fun x=>f x*g x+f x*b+a*g x) μ := h₁.add (hg.const_mul a)
  rw [integral_add h₂ (integrable_const (a*b)),
    integral_add h₁ (hg.const_mul a),
    integral_add hfg (hf.mul_const b),integral_mul_const,integral_const_mul,
    integral_const,probReal_univ,one_smul]

namespace PlanarGaussianStep

/-- The first displacement moments are integrable under each actual
Gaussian transition. The current state is fixed, not assumed integrable. -/
theorem kernel_increment_integrable (d : PlanarGaussianStep) (z : ℝ×ℝ) :
    Integrable (fun y=>y.1-z.1) (d.kernel z) ∧
    Integrable (fun y=>y.2-z.2) (d.kernel z) := by
  have hi:=d.kernel_centered_integrable z
  constructor
  · convert hi.1.add (integrable_const (d.meanX z-z.1)) using 1
    ext y
    simp only [Pi.add_apply]
    ring
  · convert hi.2.add (integrable_const (d.meanY z-z.2)) using 1
    ext y
    simp only [Pi.add_apply]
    ring

/-- All three raw quadratic displacement moments are integrable, including
the mixed one. No moment of the starting-state distribution is required. -/
theorem kernel_increment_quadratic_integrable (d : PlanarGaussianStep) (z : ℝ×ℝ) :
    Integrable (fun y=>(y.1-z.1)^2) (d.kernel z) ∧
    Integrable (fun y=>(y.1-z.1)*(y.2-z.2)) (d.kernel z) ∧
    Integrable (fun y=>(y.2-z.2)^2) (d.kernel z) := by
  have hi:=d.kernel_centered_integrable z
  have hq:=d.kernel_centered_quadratic_integrable z
  have hx : Integrable (fun y=>(y.1-d.meanX z)*(y.1-d.meanX z)) (d.kernel z) := by
    simpa only [pow_two] using hq.1
  have hy : Integrable (fun y=>(y.2-d.meanY z)*(y.2-d.meanY z)) (d.kernel z) := by
    simpa only [pow_two] using hq.2.2
  refine ⟨?_,?_,?_⟩
  · convert integrable_shifted_product hi.1 hi.1 hx (d.meanX z-z.1) (d.meanX z-z.1) using 1
    ext y
    ring
  · convert integrable_shifted_product hi.1 hi.2 hq.2.1 (d.meanX z-z.1) (d.meanY z-z.2) using 1
    ext y
    ring
  · convert integrable_shifted_product hi.2 hi.2 hy (d.meanY z-z.2) (d.meanY z-z.2) using 1
    ext y
    ring

/-- The exact raw second displacement moments are the centered covariance
plus the outer product of the mean displacement. -/
theorem kernel_raw_second_moments (d : PlanarGaussianStep) (z : ℝ×ℝ) :
    (∫y,(y.1-z.1)^2 ∂d.kernel z)=(d.lowerXX z)^2+(d.meanX z-z.1)^2 ∧
    (∫y,(y.1-z.1)*(y.2-z.2) ∂d.kernel z)=
      d.lowerXX z*d.lowerYX z+(d.meanX z-z.1)*(d.meanY z-z.2) ∧
    (∫y,(y.2-z.2)^2 ∂d.kernel z)=
      (d.lowerYX z)^2+(d.lowerYY z)^2+(d.meanY z-z.2)^2 := by
  have hi:=d.kernel_centered_integrable z
  have hq:=d.kernel_centered_quadratic_integrable z
  have hm:=d.kernel_centered_means z
  have hc:=d.kernel_centered_covariance z
  have hx : Integrable (fun y=>(y.1-d.meanX z)*(y.1-d.meanX z)) (d.kernel z) := by
    simpa only [pow_two] using hq.1
  have hy : Integrable (fun y=>(y.2-d.meanY z)*(y.2-d.meanY z)) (d.kernel z) := by
    simpa only [pow_two] using hq.2.2
  have ex (y : ℝ×ℝ) : y.1-z.1=(y.1-d.meanX z)+(d.meanX z-z.1) := by ring
  have ey (y : ℝ×ℝ) : y.2-z.2=(y.2-d.meanY z)+(d.meanY z-z.2) := by ring
  refine ⟨?_,?_,?_⟩
  · have he:=integral_shifted_product hi.1 hi.1 hx (d.meanX z-z.1) (d.meanX z-z.1)
    rw [hm.1] at he
    have hc' : (∫y,(y.1-d.meanX z)*(y.1-d.meanX z) ∂d.kernel z)=(d.lowerXX z)^2 := by
      simpa only [pow_two] using hc.1
    rw [hc'] at he
    simpa only [←ex,zero_mul,mul_zero,add_zero,←pow_two] using he
  · have he:=integral_shifted_product hi.1 hi.2 hq.2.1 (d.meanX z-z.1) (d.meanY z-z.2)
    rw [hm.1,hm.2,hc.2.1] at he
    simpa only [←ex,←ey,zero_mul,mul_zero,add_zero] using he
  · have he:=integral_shifted_product hi.2 hi.2 hy (d.meanY z-z.2) (d.meanY z-z.2)
    rw [hm.2] at he
    have hc' : (∫y,(y.2-d.meanY z)*(y.2-d.meanY z) ∂d.kernel z)=
        (d.lowerYX z)^2+(d.lowerYY z)^2 := by
      simpa only [pow_two] using hc.2.2
    rw [hc'] at he
    simpa only [←ey,zero_mul,mul_zero,add_zero,←pow_two] using he

end PlanarGaussianStep
namespace PlanarCoefficientField

/-- For the real time-integrated Euler kernel the raw second moments use
the cell covariance and the actual cell drift. Time continuity is not used. -/
theorem eulerStep_raw_second_moments (d : PlanarCoefficientField)
    (t h ε : ℝ) (hh : 0<h) (hε : 0<ε) (z : ℝ×ℝ)
    (hi : ∀i,IntegrableOn (fun s=>d.covariance i (s,z)) (Ioc t (t+h)))
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) :
    (∫y,(y.1-z.1)^2 ∂(d.eulerStep t h).kernel z)=
      planarCellIntegral (d.covariance 0) t h z+(planarCellIntegral (d.drift 0) t h z)^2 ∧
    (∫y,(y.1-z.1)*(y.2-z.2) ∂(d.eulerStep t h).kernel z)=
      planarCellIntegral (d.covariance 1) t h z+
        planarCellIntegral (d.drift 0) t h z*planarCellIntegral (d.drift 1) t h z ∧
    (∫y,(y.2-z.2)^2 ∂(d.eulerStep t h).kernel z)=
      planarCellIntegral (d.covariance 2) t h z+(planarCellIntegral (d.drift 1) t h z)^2 := by
  have hf:=d.eulerStep_factorization t h ε hh hε z hi hell
  have hm:=(d.eulerStep t h).kernel_raw_second_moments z
  rw [hf.1,hf.2.1,hf.2.2] at hm
  simpa only [eulerStep,add_sub_cancel_left] using hm

end PlanarCoefficientField
end
end LSV
