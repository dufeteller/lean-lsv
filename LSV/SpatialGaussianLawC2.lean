import LSV.SpatialGaussianJetPairing
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- In the plane, genuine C1 partial derivatives give genuine C2
regularity; the derivative is reconstructed in the two coordinate directions. -/
theorem spatial_contDiff_two_of_partials (f : ℝ × ℝ → ℝ)
    (hf : Differentiable ℝ f) (hx : ContDiff ℝ 1 (partialX f))
    (hy : ContDiff ℝ 1 (partialY f)) : ContDiff ℝ 2 f := by
  apply (contDiff_succ_iff_fderiv_apply (n := (1 : ℕ∞ω))).mpr
  refine ⟨hf, by simp, ?_⟩
  intro v
  have he : (fun z => fderiv ℝ f z v) =
      (fun z => v.1 * partialX f z + v.2 * partialY f z) := by
    funext z
    have hv : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    rfl
  rw [he]
  exact (contDiff_const.mul hx).add (contDiff_const.mul hy)

/-- The C2 regularity follows from the already differentiated Gaussian
integrals; no spatial derivative of the original signed weight is used. -/
theorem spatialGaussianLawWeight_contDiff_two (μ : ProbabilityMeasure (ℝ × ℝ))
    (A : ℝ) (hA : 0 < A) (f : ℝ × ℝ → ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ × ℝ))) :
    ContDiff ℝ 2 (spatialGaussianLawWeight μ A f) := by
  have h := spatialGaussianLawWeight_jet_contDiff_one μ A hA f hfm hfi
  exact spatial_contDiff_two_of_partials _ ((h 0).differentiable (by norm_num)) (h 1) (h 2)

theorem spatialGaussianLawDensity_contDiff_two (μ : ProbabilityMeasure (ℝ × ℝ))
    (A : ℝ) (hA : 0 < A) : ContDiff ℝ 2 (spatialGaussianLawDensity μ A) :=
  spatialGaussianLawWeight_contDiff_two μ A hA (fun _ => 1) measurable_const (integrable_const 1)

theorem spatialGaussianConditionalWeight_contDiff_two (μ : ProbabilityMeasure (ℝ × ℝ))
    (A : ℝ) (hA : 0 < A) (f : ℝ × ℝ → ℝ) (hfm : Measurable f)
    (hfi : Integrable f (μ : Measure (ℝ × ℝ))) :
    ContDiff ℝ 2 (spatialGaussianConditionalWeight μ A f) :=
  (spatialGaussianLawWeight_contDiff_two μ A hA f hfm hfi).div
    (spatialGaussianLawDensity_contDiff_two μ A hA)
    (fun z => (spatialGaussianLawDensity_positive μ A hA z).ne')

/-- One common bound for the values and first Fréchet derivatives of
ALL six real jets. In particular, this bounds both rows of the Hessian.
The dependence on the original signed weight remains linear in its L1 norm. -/
theorem spatialGaussianLawWeight_jet_uniform_C1_bound (lo hi : ℝ) (hlo : 0 < lo) :
    ∃B : ℝ, 0 ≤ B ∧ ∀(μ : ProbabilityMeasure (ℝ × ℝ)) (A : ℝ), A ∈ Icc lo hi →
      ∀f : ℝ × ℝ → ℝ, Measurable f → Integrable f (μ : Measure (ℝ × ℝ)) →
      ∀i : Fin 6, ∀z,
        ‖spatialTestJet (spatialGaussianLawWeight μ A f) i z‖ ≤
          B * (∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) ∧
        ‖fderiv ℝ (spatialTestJet (spatialGaussianLawWeight μ A f) i) z‖ ≤
          B * (∫y, ‖f y‖ ∂(μ : Measure (ℝ × ℝ))) := by
  obtain ⟨B, hB, hb⟩ := spatialGaussianTensor_uniform_C1_bound lo hi hlo
  refine ⟨B, hB, ?_⟩
  intro μ A hA f hfm hfi i z
  rw [spatialGaussianLawWeight_jet μ A (hlo.trans_le hA.1) f hfm hfi i]
  let K := spatialGaussianJet A i
  have hK : ContDiff ℝ 1 K :=
    (spatialGaussianTensor_contDiff A _ _).of_le (by simp)
  have hK0 (y : ℝ × ℝ) : ‖K y‖ ≤ B := (hb A hA _ _ y).1
  have hK1 (y : ℝ × ℝ) : ‖fderiv ℝ K y‖ ≤ B := (hb A hA _ _ y).2
  constructor
  · have hh := norm_integral_le_of_norm_le (hfi.norm.const_mul B)
      (ae_of_all (μ : Measure (ℝ × ℝ)) (fun y =>
        (norm_mul (K (z-y)) (f y)).trans_le
          (mul_le_mul_of_nonneg_right (hK0 (z-y)) (norm_nonneg _))))
    simpa only [spatialWeightedConvolution, integral_const_mul] using hh
  · exact spatialWeightedConvolution_fderiv_bound _ K f hK hfm hfi B B hK0 hK1 z

end
end LSV
