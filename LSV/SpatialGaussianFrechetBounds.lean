import LSV.SpatialGaussianHeatEquation
import LSV.ScalarFrozenGaussianHigherDerivatives

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem spatial_linear_norm_le (L : (ℝ×ℝ)→L[ℝ]ℝ)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (ha : ‖L (1,0)‖≤A) (hb : ‖L (0,1)‖≤B) : ‖L‖≤A+B := by
  apply L.opNorm_le_bound (add_nonneg hA hB)
  intro v
  have he : v=v.1 • (1,0)+v.2 • (0,1):=by ext <;> simp
  calc
    ‖L v‖=‖v.1 • L (1,0)+v.2 • L (0,1)‖:=by conv_lhs => rw [he]; rw [map_add,map_smul,map_smul]
    _≤‖v.1‖*‖L (1,0)‖+‖v.2‖*‖L (0,1)‖:=by simpa only [norm_smul] using norm_add_le (v.1 • L (1,0)) (v.2 • L (0,1))
    _≤‖v.1‖*A+‖v.2‖*B:=add_le_add
      (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    _≤‖v‖*A+‖v‖*B:=add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)
    _=(A+B)*‖v‖:=by ring

/-- Bounds for the real Fréchet derivative, uniform in space and over a
positive compact interval of variances. These are derived from the
explicit Gaussian, not imposed on the smoothed law. -/
theorem spatialGaussianKernel_uniform_frechet_bound (lo hi : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀A∈Icc lo hi,∀z : ℝ×ℝ,
      ‖spatialGaussianKernel A z‖≤B ∧ ‖fderiv ℝ (spatialGaussianKernel A) z‖≤B := by
  obtain ⟨B,hB,hb⟩:=scalarGaussian_jets_uniform_bound lo hi hlo
  refine ⟨2*B^2,by positivity,?_⟩
  intro A hA z
  have hp:=hlo.trans_le hA.1
  have hx:=hb A hA 0 z.1
  have hy:=hb A hA 0 z.2
  have hg : spatialGaussianKernel A z=
      gaussianPDFReal 0 A.toNNReal z.1*gaussianPDFReal 0 A.toNNReal z.2:=by
    simp only [spatialGaussianKernel,gaussianHeatKernel_eq_pdf A _ hp.le]
  have hX : partialX (spatialGaussianKernel A) z=
      scalarGaussianFirst 0 A z.1*gaussianPDFReal 0 A.toNNReal z.2:=by
    simp only [spatialGaussianKernel_partialX A hp,hg]
    simp only [scalarGaussianFirst,sub_zero]
    ring
  have hY : partialY (spatialGaussianKernel A) z=
      gaussianPDFReal 0 A.toNNReal z.1*scalarGaussianFirst 0 A z.2:=by
    simp only [spatialGaussianKernel_partialY A hp,hg]
    simp only [scalarGaussianFirst,sub_zero]
    ring
  have hxy : ‖spatialGaussianKernel A z‖≤B^2:=by
    rw [Real.norm_eq_abs,hg,abs_mul,pow_two]
    exact mul_le_mul hx.1 hy.1 (abs_nonneg _) hB
  have hxb : ‖partialX (spatialGaussianKernel A) z‖≤B^2:=by
    rw [Real.norm_eq_abs,hX,abs_mul,pow_two]
    exact mul_le_mul hx.2.1 hy.1 (abs_nonneg _) hB
  have hyb : ‖partialY (spatialGaussianKernel A) z‖≤B^2:=by
    rw [Real.norm_eq_abs,hY,abs_mul,pow_two]
    exact mul_le_mul hx.1 hy.2.1 (abs_nonneg _) hB
  refine ⟨hxy.trans (by nlinarith [sq_nonneg B]),?_⟩
  have hh:=spatial_linear_norm_le (fderiv ℝ (spatialGaussianKernel A) z) (B^2) (B^2)
    (sq_nonneg B) (sq_nonneg B) hxb hyb
  linarith

end
end LSV
