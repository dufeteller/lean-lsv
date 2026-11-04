import LSV.SpatialGaussianLawSmoothing
import LSV.ScalarGaussianVarianceDerivative
import LSV.SmoothDivergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- The variance derivative of the centred Gaussian is half its second
spatial derivative. This is proved from the explicit kernel. -/
theorem gaussianHeatKernel_hasDerivAt_variance (A x : ℝ) (hA : 0<A) :
    HasDerivAt (fun u=>gaussianHeatKernel u x)
      (((x^2/A^2-1/A)*gaussianHeatKernel A x)/2) A := by
  have hAn : A≠0:=ne_of_gt hA
  have hd:=((hasDerivAt_const A (-(x^2))).div
    ((hasDerivAt_id A).const_mul 2) (by positivity : 2*A≠0)).exp
  have he : HasDerivAt (fun u : ℝ=>Real.exp (-(x^2)/(2*u)))
      ((x^2/(2*A^2))*Real.exp (-(x^2)/(2*A))) A:=by
    convert hd using 1
    · rfl
    · simp only [id_eq,mul_one,zero_mul,zero_sub,Pi.div_apply]
      field_simp [hAn]
      <;> ring
  have hh:=(scalarGaussian_prefactor_hasDerivAt A hA).mul he
  convert hh using 1
  · rfl
  · dsimp only [gaussianHeatKernel]
    field_simp [hAn]
    <;> ring

theorem gaussianHeatKernel_contDiff (A : ℝ) : ContDiff ℝ ∞ (gaussianHeatKernel A) := by
  unfold gaussianHeatKernel
  fun_prop

theorem spatialGaussianKernel_contDiff (A : ℝ) : ContDiff ℝ ∞ (spatialGaussianKernel A) :=
  ((gaussianHeatKernel_contDiff A).comp contDiff_fst).mul
    ((gaussianHeatKernel_contDiff A).comp contDiff_snd)

theorem gaussianHeatKernel_hasDerivAt_space (A x : ℝ) (hA : 0<A) :
    HasDerivAt (gaussianHeatKernel A) (-x/A*gaussianHeatKernel A x) x := by
  have he : gaussianHeatKernel A=gaussianPDFReal 0 A.toNNReal:=by
    funext y
    exact gaussianHeatKernel_eq_pdf A y hA.le
  rw [he]
  simpa only [scalarGaussianFirst,sub_zero] using scalarGaussian_hasDerivAt 0 A x hA

theorem gaussianHeatKernel_deriv (A : ℝ) (hA : 0<A) :
    deriv (gaussianHeatKernel A)=fun x=>-x/A*gaussianHeatKernel A x := by
  funext x
  exact (gaussianHeatKernel_hasDerivAt_space A x hA).deriv

theorem gaussianHeatKernel_deriv_two (A : ℝ) (hA : 0<A) :
    deriv (deriv (gaussianHeatKernel A))=fun x=>(x^2/A^2-1/A)*gaussianHeatKernel A x := by
  have he : gaussianHeatKernel A=gaussianPDFReal 0 A.toNNReal:=by
    funext x
    exact gaussianHeatKernel_eq_pdf A x hA.le
  rw [he,scalarGaussian_deriv_two 0 A hA]
  funext x
  simp only [scalarGaussianSecond,sub_zero,←he]

/-- True spatial first derivatives of the product Gaussian. -/
theorem spatialGaussianKernel_partialX (A : ℝ) (hA : 0<A) :
    partialX (spatialGaussianKernel A)=fun z=>-z.1/A*spatialGaussianKernel A z := by
  funext z
  exact (smooth_slice_derivative_x _ (spatialGaussianKernel_contDiff A) z.1 z.2).unique
    (by convert (gaussianHeatKernel_hasDerivAt_space A z.1 hA).mul_const (gaussianHeatKernel A z.2) using 1 <;> dsimp [spatialGaussianKernel] <;> ring)

theorem spatialGaussianKernel_partialY (A : ℝ) (hA : 0<A) :
    partialY (spatialGaussianKernel A)=fun z=>-z.2/A*spatialGaussianKernel A z := by
  funext z
  exact (smooth_slice_derivative_y _ (spatialGaussianKernel_contDiff A) z.1 z.2).unique
    (by convert (gaussianHeatKernel_hasDerivAt_space A z.2 hA).const_mul (gaussianHeatKernel A z.1) using 1 <;> dsimp [spatialGaussianKernel] <;> ring)

theorem spatialGaussianKernel_partialXX (A : ℝ) (hA : 0<A) :
    partialX (partialX (spatialGaussianKernel A))=
      fun z=>(z.1^2/A^2-1/A)*spatialGaussianKernel A z := by
  have he : partialX (spatialGaussianKernel A)=
      fun z=>deriv (gaussianHeatKernel A) z.1*gaussianHeatKernel A z.2:=by
    rw [spatialGaussianKernel_partialX A hA,gaussianHeatKernel_deriv A hA]
    funext z
    dsimp [spatialGaussianKernel]
    ring
  funext z
  have hh := (smooth_slice_derivative_x _
    (smooth_partialX _ (spatialGaussianKernel_contDiff A)) z.1 z.2).deriv
  rw [←hh]
  rw [he]
  dsimp only
  rw [deriv_mul_const_field,gaussianHeatKernel_deriv_two A hA]
  dsimp [spatialGaussianKernel]
  ring

theorem spatialGaussianKernel_partialYY (A : ℝ) (hA : 0<A) :
    partialY (partialY (spatialGaussianKernel A))=
      fun z=>(z.2^2/A^2-1/A)*spatialGaussianKernel A z := by
  have he : partialY (spatialGaussianKernel A)=
      fun z=>gaussianHeatKernel A z.1*deriv (gaussianHeatKernel A) z.2:=by
    rw [spatialGaussianKernel_partialY A hA,gaussianHeatKernel_deriv A hA]
    funext z
    dsimp [spatialGaussianKernel]
    ring
  funext z
  have hh := (smooth_slice_derivative_y _
    (smooth_partialY _ (spatialGaussianKernel_contDiff A)) z.1 z.2).deriv
  rw [←hh]
  rw [he]
  dsimp only
  rw [deriv_const_mul_field,gaussianHeatKernel_deriv_two A hA]
  dsimp [spatialGaussianKernel]
  ring

/-- The genuine two-dimensional heat equation, in the variance parameter. -/
theorem spatialGaussianKernel_hasDerivAt_variance (A : ℝ) (hA : 0<A) (z : ℝ×ℝ) :
    HasDerivAt (fun u=>spatialGaussianKernel u z)
      ((partialX (partialX (spatialGaussianKernel A)) z+
        partialY (partialY (spatialGaussianKernel A)) z)/2) A := by
  have hh:=(gaussianHeatKernel_hasDerivAt_variance A z.1 hA).mul
    (gaussianHeatKernel_hasDerivAt_variance A z.2 hA)
  convert hh using 1
  · rfl
  · rw [spatialGaussianKernel_partialXX A hA,spatialGaussianKernel_partialYY A hA]
    unfold spatialGaussianKernel
    ring

/-- With variance ε(1+t), the extra covariance is exactly εI. -/
theorem spatialGaussianKernel_hasDerivAt_time (ε t : ℝ) (hε : 0<ε)
    (ht : 0≤t) (z : ℝ×ℝ) :
    HasDerivAt (fun s=>spatialGaussianKernel (ε*(1+s)) z)
      (ε/2*(partialX (partialX (spatialGaussianKernel (ε*(1+t)))) z+
        partialY (partialY (spatialGaussianKernel (ε*(1+t)))) z)) t := by
  have hh:=(spatialGaussianKernel_hasDerivAt_variance (ε*(1+t)) (by positivity) z).comp t
    (((hasDerivAt_id t).const_add 1).const_mul ε)
  convert hh using 1
  · rfl
  · simp only [mul_one]
    ring

end
end LSV
