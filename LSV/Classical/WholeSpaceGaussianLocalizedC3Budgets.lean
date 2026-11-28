import LSV.SpatialGaussianLocalizedC3Bounds
import LSV.Classical.WholeSpaceGaussianLocalC3Budgets
import LSV.Classical.WholeSpaceGaussianLocalization

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators NNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

private theorem constant_spatial_jet (c : ℝ) (j : Fin 6) :
    spatialTestJet (fun _ : ℝ × ℝ => c) j = fun _ => if j=0 then c else 0 := by
  have hx : partialX (fun _ : ℝ × ℝ => c) = fun _ => 0 := by
    funext y
    simp [partialX]
  have hy : partialY (fun _ : ℝ × ℝ => c) = fun _ => 0 := by
    funext y
    simp [partialY]
  funext z
  fin_cases j <;> simp [spatialTestJet,hx,hy,partialX,partialY]

private theorem affine_spatial_jet_bound (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (K a c : ℝ) (h : ∀j : Fin 6, ∀z, SpatialC1BoundAt (spatialTestJet f j) z K) :
    ∀j : Fin 6, ∀z, SpatialC1BoundAt
      (spatialTestJet (fun y => a*f y+c) j) z (|a| * K+|c|) := by
  intro j z
  have he : spatialTestJet (fun y => a*f y+c) j = fun y =>
      a*spatialTestJet f j y+(if j=0 then c else 0) := by
    funext y
    rw [spatialTestJet_c2_add _ _ (contDiff_const.mul (hf.of_le (by norm_num))) contDiff_const,
      spatialTestJet_c2_const_mul a f (hf.of_le (by norm_num)),constant_spatial_jet]
  rw [he]
  have hc : SpatialC1BoundAt (fun _ : ℝ × ℝ => if j=0 then c else 0) z |c| := by
    apply (SpatialC1BoundAt.const (if j=0 then c else 0) z).mono
    split_ifs <;> simp
  exact ((h j z).const_mul a).add hc

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The four coefficients actually used in the localized Euler field
have global spatial C3 budgets on one full-measure set of real times.
The compact cutoff and the extension outside the time horizon are the
existing construction, rather than a replacement coefficient family. -/
theorem localizedGaussianCoefficient_uniform_global_C3_budget (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃K : ℝ, 0 ≤ K ∧ ∀ᵐt ∂(volume : Measure ℝ), ∀i : Fin 4,
      ContDiff ℝ 3 (fun z => C.localizedGaussianCoefficient ε m i (t,z)) ∧
      ∀j : Fin 6, ∀z, SpatialC1BoundAt
        (spatialTestJet (fun y => C.localizedGaussianCoefficient ε m i (t,y)) j) z K := by
  obtain ⟨B,hB,hb⟩ := C.timeGaussianCoefficients_uniform_local_C3_budget H hlampos hi₀ ε hε
    (tsupport (spatialSmoothCutoff m)) (spatialSmoothCutoff_compact m)
  obtain ⟨K,hK,hk⟩ := spatialSmoothCutoff_product_uniform_C3_budget m B hB
  have hgood : ∀ᵐt ∂compactTimeMeasure d.T, ∀i : Fin 4,
      ContDiff ℝ 3 (fun z => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,z)) ∧
      ∀j : Fin 6, ∀z ∈ tsupport (spatialSmoothCutoff m),
        ‖spatialTestJet (fun y => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) j z‖ ≤ B ∧
        ‖fderiv ℝ (spatialTestJet
          (fun y => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) j) z‖ ≤ B := by
    filter_upwards [hb,C.timeGaussianCoefficientVector_contDiff_three H ε hε] with t ht hr
    exact fun i => ⟨hr i,ht i⟩
  have he := (ae_restrict_iff' measurableSet_Icc).mp hgood
  refine ⟨K,hK,?_⟩
  filter_upwards [he] with t ht
  intro i
  by_cases htT : t ∈ Icc 0 d.T
  · have hfi := (ht htT i).1
    have heq : (fun z => C.localizedGaussianCoefficient ε m i (t,z)) = fun z =>
        spatialSmoothCutoff m z*C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,z) := by
      funext z
      simp [localizedGaussianCoefficient,htT,spatialCompactLocalization]
    rw [heq]
    exact ⟨((spatialSmoothCutoff_smooth m).of_le (by simp)).mul hfi,
      hk _ hfi (ht htT i).2⟩
  · have heq : (fun z => C.localizedGaussianCoefficient ε m i (t,z)) = fun _ => 0 := by
      funext z
      simp [localizedGaussianCoefficient,htT]
    rw [heq]
    refine ⟨contDiff_const,?_⟩
    intro j z
    rw [constant_spatial_jet]
    simpa using (SpatialC1BoundAt.const 0 z).mono (by simpa using hK)

/-- The same localized drift and covariance have globally bounded
genuine third derivatives. The diagonal heat floor contributes only a
constant and never produces an additional drift. -/
theorem localizedGaussianField_uniform_global_C3_budget (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃K : ℝ, 0 ≤ K ∧ ∀ᵐt ∂(volume : Measure ℝ),
      (∀i : Fin 2, ContDiff ℝ 3 (fun z => (C.localizedGaussianField H ε m).drift i (t,z)) ∧
        ∀j : Fin 6, ∀z, SpatialC1BoundAt
          (spatialTestJet (fun y => (C.localizedGaussianField H ε m).drift i (t,y)) j) z K) ∧
      (∀i : Fin 3, ContDiff ℝ 3 (fun z => (C.localizedGaussianField H ε m).covariance i (t,z)) ∧
        ∀j : Fin 6, ∀z, SpatialC1BoundAt
          (spatialTestJet (fun y => (C.localizedGaussianField H ε m).covariance i (t,y)) j) z K) := by
  obtain ⟨K,hK,hk⟩ := C.localizedGaussianCoefficient_uniform_global_C3_budget H hlampos hi₀ ε hε m
  refine ⟨K+|ε|,by positivity,?_⟩
  filter_upwards [hk] with t ht
  let f := fun i : Fin 4 => fun z : ℝ × ℝ => C.localizedGaussianCoefficient ε m i (t,z)
  have ha (i : Fin 4) (a c : ℝ) (ha : |a| ≤ 1) (hc : |c| ≤ |ε|) :
      ContDiff ℝ 3 (fun z => a*f i z+c) ∧ ∀j : Fin 6, ∀z,
        SpatialC1BoundAt (spatialTestJet (fun y => a*f i y+c) j) z (K+|ε|) := by
    refine ⟨(contDiff_const.mul (ht i).1).add contDiff_const,?_⟩
    intro j z
    apply (affine_spatial_jet_bound (f i) (ht i).1 K a c (ht i).2 j z).mono
    have hh := mul_le_mul_of_nonneg_right ha hK
    linarith
  constructor
  · intro i
    fin_cases i
    · have hh := ha 0 (-1/2) 0 (by norm_num) (by simp)
      have he : (fun z => (C.localizedGaussianField H ε m).drift 0 (t,z)) =
          fun z => (-1/2:ℝ)*f 0 z+0 := by
        funext z
        change -f 0 z/2=(-1/2:ℝ)*f 0 z+0
        ring
      change ContDiff ℝ 3 (fun z => (C.localizedGaussianField H ε m).drift 0 (t,z)) ∧
        ∀j : Fin 6, ∀z, SpatialC1BoundAt
          (spatialTestJet (fun y => (C.localizedGaussianField H ε m).drift 0 (t,y)) j) z (K+|ε|)
      rw [he]
      exact hh
    · change ContDiff ℝ 3 (f 3) ∧ ∀j : Fin 6, ∀z,
        SpatialC1BoundAt (spatialTestJet (f 3) j) z (K+|ε|)
      simpa only [one_mul,add_zero] using ha 3 1 0 (by norm_num) (by simp)
  · intro i
    fin_cases i
    · change ContDiff ℝ 3 (fun z => f 0 z+ε) ∧ ∀j : Fin 6, ∀z,
        SpatialC1BoundAt (spatialTestJet (fun y => f 0 y+ε) j) z (K+|ε|)
      simpa only [one_mul] using ha 0 1 ε (by norm_num) le_rfl
    · change ContDiff ℝ 3 (f 1) ∧ ∀j : Fin 6, ∀z,
        SpatialC1BoundAt (spatialTestJet (f 1) j) z (K+|ε|)
      simpa only [one_mul,add_zero] using ha 1 1 0 (by norm_num) (by simp)
    · change ContDiff ℝ 3 (fun z => f 2 z+ε) ∧ ∀j : Fin 6, ∀z,
        SpatialC1BoundAt (spatialTestJet (fun y => f 2 y+ε) j) z (K+|ε|)
      simpa only [one_mul] using ha 2 1 ε (by norm_num) le_rfl

/-- In particular, the same Hessian entries admit a uniform global
spatial Lipschitz bound. This modulus is derived from the C3 budget. -/
theorem localizedGaussianField_uniform_global_jet_lipschitz (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃K : ℝ≥0, ∀ᵐt ∂(volume : Measure ℝ),
      (∀i : Fin 2, ∀j : Fin 6, LipschitzWith K
        (spatialTestJet (fun z => (C.localizedGaussianField H ε m).drift i (t,z)) j)) ∧
      (∀i : Fin 3, ∀j : Fin 6, LipschitzWith K
        (spatialTestJet (fun z => (C.localizedGaussianField H ε m).covariance i (t,z)) j)) := by
  obtain ⟨K,hK,hk⟩ := C.localizedGaussianField_uniform_global_C3_budget H hlampos hi₀ ε hε m
  refine ⟨⟨K,hK⟩,?_⟩
  filter_upwards [hk] with t ht
  constructor
  · intro i j
    exact lipschitzWith_of_nnnorm_fderiv_le (fun z => ((ht.1 i).2 j z).differentiable)
      (fun z => ((ht.1 i).2 j z).derivative_bound)
  · intro i j
    exact lipschitzWith_of_nnnorm_fderiv_le (fun z => ((ht.2 i).2 j z).differentiable)
      (fun z => ((ht.2 i).2 j z).derivative_bound)

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
