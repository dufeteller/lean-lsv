import LSV.SpatialKernelTest
import LSV.ScalarFrozenGaussianHigherDerivatives

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LSV
noncomputable section

/-- The actual variance derivative of the product Gaussian, defined by
its explicit polynomial formula also away from positive variances. -/
def spatialGaussianVarianceRate (A : ℝ) (z : ℝ×ℝ) : ℝ :=
  ((z.1^2/A^2-1/A)*spatialGaussianKernel A z+
    (z.2^2/A^2-1/A)*spatialGaussianKernel A z)/2

theorem spatialGaussianVarianceRate_continuous (A : ℝ) :
    Continuous (spatialGaussianVarianceRate A) := by
  have hK:=spatialGaussianKernel_continuous A
  unfold spatialGaussianVarianceRate
  fun_prop

theorem spatialGaussianVarianceRate_measurable :
    Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialGaussianVarianceRate w.1 w.2) := by
  unfold spatialGaussianVarianceRate spatialGaussianKernel gaussianHeatKernel
  fun_prop

theorem spatialGaussianVarianceRate_eq (A : ℝ) (hA : 0<A) :
    spatialGaussianVarianceRate A=fun z=>
      (partialX (partialX (spatialGaussianKernel A)) z+
        partialY (partialY (spatialGaussianKernel A)) z)/2 := by
  rw [spatialGaussianKernel_partialXX A hA,spatialGaussianKernel_partialYY A hA]
  rfl

theorem spatialGaussianKernel_variance_derivative (A : ℝ) (hA : 0<A) (z : ℝ×ℝ) :
    HasDerivAt (fun u=>spatialGaussianKernel u z) (spatialGaussianVarianceRate A z) A := by
  rw [spatialGaussianVarianceRate_eq A hA]
  exact spatialGaussianKernel_hasDerivAt_variance A hA z

/-- Uniform global spatial bounds for both the kernel and its variance
derivative, on every positive compact interval of variances. -/
theorem spatialGaussianKernel_variance_uniform_bound (lo hi : ℝ) (hlo : 0<lo) :
    ∃ B : ℝ,0≤B ∧ ∀A∈Icc lo hi,∀z : ℝ×ℝ,
      ‖spatialGaussianKernel A z‖≤B ∧ ‖spatialGaussianVarianceRate A z‖≤B := by
  obtain ⟨B,hB,hb⟩:=scalarGaussian_jets_uniform_bound lo hi hlo
  refine ⟨B^2,sq_nonneg B,?_⟩
  intro A hA z
  have hp:=hlo.trans_le hA.1
  have hx:=hb A hA 0 z.1
  have hy:=hb A hA 0 z.2
  have hg : spatialGaussianKernel A z=
      gaussianPDFReal 0 A.toNNReal z.1*gaussianPDFReal 0 A.toNNReal z.2 := by
    simp only [spatialGaussianKernel,gaussianHeatKernel_eq_pdf A _ hp.le]
  have he : spatialGaussianVarianceRate A z=
      (scalarGaussianSecond 0 A z.1*gaussianPDFReal 0 A.toNNReal z.2+
        gaussianPDFReal 0 A.toNNReal z.1*scalarGaussianSecond 0 A z.2)/2 := by
    simp only [spatialGaussianVarianceRate,hg,scalarGaussianSecond,sub_zero]
    ring
  have hxy : |gaussianPDFReal 0 A.toNNReal z.1*gaussianPDFReal 0 A.toNNReal z.2|≤B^2:=by
    rw [abs_mul,pow_two]
    exact mul_le_mul hx.1 hy.1 (abs_nonneg _) hB
  have hxx : |scalarGaussianSecond 0 A z.1*gaussianPDFReal 0 A.toNNReal z.2|≤B^2:=by
    rw [abs_mul,pow_two]
    exact mul_le_mul hx.2.2.1 hy.1 (abs_nonneg _) hB
  have hyy : |gaussianPDFReal 0 A.toNNReal z.1*scalarGaussianSecond 0 A z.2|≤B^2:=by
    rw [abs_mul,pow_two]
    exact mul_le_mul hx.1 hy.2.2.1 (abs_nonneg _) hB
  constructor
  · simpa only [Real.norm_eq_abs,hg] using hxy
  · rw [Real.norm_eq_abs,he,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hxx hyy))
      (by norm_num : (0:ℝ)≤2)).trans (by ring_nf;exact le_rfl)

/-- Differentiating the actual convolution in variance. Its dominating
function is a constant times |φ(z-y)|, whose integrability is proved from
that of φ. There is no assumed derivative-under-integral identity. -/
theorem spatialGaussianTest_hasDerivAt_variance (A : ℝ) (hA : 0<A)
    (φ : ℝ×ℝ→ℝ) (hφ : Continuous φ) (hi : Integrable φ volume) (z : ℝ×ℝ) :
    HasDerivAt (fun u=>spatialGaussianTest u φ z)
      (spatialKernelTest (spatialGaussianVarianceRate A) φ z) A := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianKernel_variance_uniform_bound (A/2) (2*A) (by positivity)
  have hAin : A∈Icc (A/2) (2*A):=⟨by linarith,by linarith⟩
  have hs : Ioo (A/2) (2*A)∈𝓝 A:=Ioo_mem_nhds (by linarith) (by linarith)
  let F:=fun u y=>spatialGaussianKernel u y*φ (z-y)
  let F':=fun u y=>spatialGaussianVarianceRate u y*φ (z-y)
  have hf : ∀ᶠ u in 𝓝 A,AEStronglyMeasurable (F u) volume:=Eventually.of_forall (fun u=>
    ((spatialGaussianKernel_continuous u).mul
      (hφ.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  have hfi : Integrable (F A) volume:=(hi.comp_sub_left z).bdd_mul
    (spatialGaussianKernel_continuous A).aestronglyMeasurable
    (ae_of_all volume (fun y=>(hb A hAin y).1))
  have hfm : AEStronglyMeasurable (F' A) volume:=
    ((spatialGaussianVarianceRate_continuous A).mul
      (hφ.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbd : ∀ᵐy∂(volume:Measure (ℝ×ℝ)),∀u∈Ioo (A/2) (2*A),
      ‖F' u y‖≤B*‖φ (z-y)‖:=ae_of_all _ (fun y u hu=>by
    rw [show F' u y=spatialGaussianVarianceRate u y*φ (z-y) from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_right (hb u ⟨hu.1.le,hu.2.le⟩ y).2 (norm_nonneg _))
  have hd : ∀ᵐy∂(volume:Measure (ℝ×ℝ)),∀u∈Ioo (A/2) (2*A),HasDerivAt (fun v=>F v y) (F' u y) u:=
    ae_of_all _ (fun y u hu=>(spatialGaussianKernel_variance_derivative u
      (by linarith [hu.1]) y).mul_const (φ (z-y)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hf hfi hfm hbd
    ((hi.norm.comp_sub_left z).const_mul B) hd).2

end
end LSV
