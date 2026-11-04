import LSV.ScalarTaylorGeneratorError
import LSV.ScalarEulerQuadraticCompensator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The uncentred second increment moment includes the square of the drift. -/
theorem scalarEulerKernel_increment_second (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (x : ℝ) :
    (∫ y,(y-x)^2 ∂d.scalarEulerKernel t h x)=
      h*d.scalarEulerVariance t h x+(h*d.scalarEulerVariance t h x)^2/4 := by
  have he := d.scalarEulerKernel_innovation_shifted_second t h hh x
    (-h*d.scalarEulerVariance t h x/2)
  convert he using 1
  · congr 1; funext y; congr 1; ring
  · ring

/-- One-step consistency of the actual Euler kernel with the scalar generator.
All integrability is derived from Gaussian increments and Taylor's theorem.
The only derivative assumptions concern the test function; `a` remains Borel
in time with the original bounds. -/
theorem scalarEulerKernel_generator_defect (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (hT : h≤d.T) (x : ℝ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (B₂ B₃ : ℝ)
    (hB₂ : ∀ x,|iteratedDeriv 2 φ x|≤B₂)
    (hB₃ : ∀ x,|iteratedDeriv 3 φ x|≤B₃) :
    |(∫ y,φ y ∂d.scalarEulerKernel t h x)-φ x-
      (h*d.scalarEulerVariance t h x)/2*(iteratedDeriv 2 φ x-deriv φ x)|≤
      h*(2*B₃*Real.exp (d.amax/2*(1+Real.sqrt d.T))*Real.sqrt h+
        B₂*d.amax^2*h/8) := by
  let μ := d.scalarEulerKernel t h x
  let v := d.scalarEulerVariance t h x
  let R : ℝ → ℝ := fun y=>φ y-φ x-deriv φ x*(y-x)-iteratedDeriv 2 φ x*(y-x)^2/2
  have hB₂0 : 0≤B₂ := (abs_nonneg _).trans (hB₂ x)
  have hB₃0 : 0≤B₃ := (abs_nonneg _).trans (hB₃ x)
  have hδ : MemLp (fun y=>y-x) 2 μ := by
    dsimp [μ]
    rw [d.scalarEulerKernel_apply]
    exact (memLp_id_gaussianReal 2).sub (memLp_const x)
  have hiδ := hδ.integrable (by norm_num)
  have hi3 := d.scalarEulerKernel_increment_third_integrable t h x
  have hφm : Measurable φ := hφ.continuous.measurable
  have hR (y : ℝ) : |R y|≤B₃*|y-x|^3/6 :=
    scalar_second_taylor_remainder φ hφ B₃ hB₃ x y
  have hiR : Integrable R μ := by
    apply Integrable.mono' ((hi3.const_mul B₃).div_const 6) (by
      dsimp [R]; exact (by fun_prop : Measurable _).aestronglyMeasurable)
    exact ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using hR y)
  have hiq : Integrable (fun y=>iteratedDeriv 2 φ x*(y-x)^2/2) μ :=
    (hδ.integrable_sq.const_mul _).div_const 2
  have hiφ : Integrable φ μ := by
    convert ((hiR.add (integrable_const (φ x))).add
      (hiδ.const_mul (deriv φ x))).add hiq using 1
    funext y
    dsimp [R]
    ring
  have hmean : (∫ y,y-x ∂μ)=-h*v/2 := d.scalarEulerKernel_mean_increment t h x
  have hsecond : (∫ y,(y-x)^2 ∂μ)=h*v+(h*v)^2/4 :=
    d.scalarEulerKernel_increment_second t h hh x
  have hRint : (∫ y,R y ∂μ)=(∫ y,φ y ∂μ)-φ x-
      deriv φ x*(-h*v/2)-iteratedDeriv 2 φ x*(h*v+(h*v)^2/4)/2 := by
    have hi1 : Integrable (fun y=>φ y-φ x) μ := hiφ.sub (integrable_const (φ x))
    have hi2 : Integrable (fun y=>φ y-φ x-deriv φ x*(y-x)) μ :=
      hi1.sub (hiδ.const_mul (deriv φ x))
    dsimp only [R]
    rw [integral_sub hi2 hiq,
      integral_sub hi1 (hiδ.const_mul (deriv φ x)),
      integral_sub hiφ (integrable_const (φ x)),integral_const_mul,
      integral_div,integral_const_mul,hmean,hsecond]
    simp [μ]
  have hRbound : |∫ y,R y ∂μ|≤
      (B₃/6)*(12*Real.exp (d.amax/2*(1+Real.sqrt d.T))*h*Real.sqrt h) := by
    have hb := integral_mono_ae hiR.abs ((hi3.const_mul B₃).div_const 6)
      (ae_of_all _ hR)
    rw [integral_div,integral_const_mul] at hb
    have hn := norm_integral_le_integral_norm R (μ:=μ)
    simp only [Real.norm_eq_abs] at hn
    calc |∫ y,R y ∂μ|≤(B₃/6)*(∫ y,|y-x|^3 ∂μ) := by nlinarith [hn,hb]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (d.scalarEulerKernel_increment_third_moment t h hh hT x) (by positivity)
  have hv := d.scalarEulerVariance_bounds t h hh x
  have hv0 : 0≤v := d.amin_pos.le.trans hv.1
  have hA0 : 0≤d.amax := hv0.trans hv.2
  have hvsq : (h*v)^2≤d.amax^2*h^2 := by
    have hs := mul_self_le_mul_self (mul_nonneg hh.le hv0)
      (mul_le_mul_of_nonneg_left hv.2 hh.le)
    nlinarith [hs]
  have hcorr : |iteratedDeriv 2 φ x*(h*v)^2/8|≤B₂*d.amax^2*h^2/8 := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (h*v))]
    norm_num
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_right (hB₂ x) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hvsq hB₂0)
  have he : (∫ y,φ y ∂μ)-φ x-(h*v)/2*(iteratedDeriv 2 φ x-deriv φ x)=
      (∫ y,R y ∂μ)+iteratedDeriv 2 φ x*(h*v)^2/8 := by rw [hRint]; ring
  change |(∫ y,φ y ∂μ)-φ x-(h*v)/2*(iteratedDeriv 2 φ x-deriv φ x)|≤_
  rw [he]
  exact (abs_add_le _ _).trans (by nlinarith [hRbound,hcorr])

/-- The accumulated local truncation errors are uniformly O(sqrt h + h)
on a bounded horizon, for every choice of grid locations. -/
theorem scalarEulerKernel_generator_defect_sum (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (hT : h≤d.T) (n : ℕ) (hnT : (n:ℝ)*h≤d.T)
    (z : ℕ → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (B₂ B₃ : ℝ)
    (hB₂ : ∀ x,|iteratedDeriv 2 φ x|≤B₂)
    (hB₃ : ∀ x,|iteratedDeriv 3 φ x|≤B₃) :
    |∑ k∈Finset.range n,((∫ y,φ y ∂d.scalarEulerKernel ((k:ℝ)*h) h (z k))-φ (z k)-
      (h*d.scalarEulerVariance ((k:ℝ)*h) h (z k))/2*
        (iteratedDeriv 2 φ (z k)-deriv φ (z k)))|≤
      d.T*(2*B₃*Real.exp (d.amax/2*(1+Real.sqrt d.T))*Real.sqrt h+
        B₂*d.amax^2*h/8) := by
  let E := 2*B₃*Real.exp (d.amax/2*(1+Real.sqrt d.T))*Real.sqrt h+
        B₂*d.amax^2*h/8
  have hB₂0 : 0≤B₂ := (abs_nonneg _).trans (hB₂ 0)
  have hB₃0 : 0≤B₃ := (abs_nonneg _).trans (hB₃ 0)
  have hE : 0≤E := by dsimp [E]; positivity
  calc _ ≤ ∑ k∈Finset.range n,|(∫ y,φ y ∂d.scalarEulerKernel ((k:ℝ)*h) h (z k))-φ (z k)-
      (h*d.scalarEulerVariance ((k:ℝ)*h) h (z k))/2*
        (iteratedDeriv 2 φ (z k)-deriv φ (z k))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k∈Finset.range n,h*E := Finset.sum_le_sum (fun k _=>
      d.scalarEulerKernel_generator_defect ((k:ℝ)*h) h hh hT (z k) φ hφ B₂ B₃ hB₂ hB₃)
    _ = ((n:ℝ)*h)*E := by simp [mul_assoc]
    _ ≤ d.T*E := mul_le_mul_of_nonneg_right hnT hE

/-- The explicit summed-error budget vanishes with the mesh. -/
theorem scalarEulerKernel_generator_budget_tendsto (d : OriginalLSVCoefficientValues)
    (B₂ B₃ : ℝ) (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n=>d.T*(2*B₃*Real.exp (d.amax/2*(1+Real.sqrt d.T))*Real.sqrt (h n)+
      B₂*d.amax^2*h n/8)) atTop (𝓝 0) := by
  have hc : Continuous (fun h : ℝ=>d.T*(2*B₃*Real.exp (d.amax/2*(1+Real.sqrt d.T))*Real.sqrt h+
      B₂*d.amax^2*h/8)) := by fun_prop
  simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hh

end OriginalLSVCoefficientValues
end
end LSV
