import LSV.SpatialGaussianQuotientC3Bounds
import LSV.Classical.WholeSpaceGaussianSpatialC3

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators NNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- All six actual jets, including the three Hessian entries, have a true
first-derivative bound linear in the original weight's slice L1 norm.
The temporal L1 budget is derived from occupation integrability. -/
theorem timeGaussianCoefficient_local_C3_budget (ε : ℝ) (hε : 0 < ε)
    (S : Set (ℝ × ℝ)) (hS : IsCompact S)
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (hi : Integrable f ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel C.law C.continuous)) :
    Integrable (C.coefficientLawNorm f) (compactTimeMeasure d.T) ∧
      ∃B : ℝ, 0 ≤ B ∧ ∀ᵐt ∂compactTimeMeasure d.T, ∀j : Fin 6, ∀z ∈ S,
        ‖spatialTestJet (fun y => C.timeGaussianCoefficient ε f (t,y)) j z‖ ≤
          B*C.coefficientLawNorm f t ∧
        ‖fderiv ℝ (spatialTestJet (fun y => C.timeGaussianCoefficient ε f (t,y)) j) z‖ ≤
          B*C.coefficientLawNorm f t := by
  obtain ⟨c, hc, hcb⟩ := C.timeGaussianDensity_uniform_compact_lower ε hε S hS
  obtain ⟨B, hB, hb⟩ := spatialGaussianConditionalWeight_uniform_C3_bound ε (ε*(1+d.T)) hε c hc
  refine ⟨C.coefficientLawNorm_integrable f hi, B, hB, ?_⟩
  filter_upwards [hi.ae_of_compProd, ae_restrict_mem measurableSet_Icc] with t hit ht
  intro j z hz
  exact hb (C.law t) (ε*(1+t)) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    (fun y => f (t,y)) (hf.comp (measurable_const.prodMk measurable_id)) hit z (hcb t ht z hz) j

/-- A common uniform-in-time compact C3 budget for the four actual
Gaussian-averaged LSV coefficients. Differentiating the xx, xy and yy jets
really gives the order-three derivatives of those same coefficients.
Only the original G0 factor moment is used; no initial price moment or
spatial derivative of an original coefficient is added. -/
theorem timeGaussianCoefficients_uniform_local_C3_budget (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (S : Set (ℝ × ℝ)) (hS : IsCompact S) :
    ∃B : ℝ, 0 ≤ B ∧ ∀ᵐt ∂compactTimeMeasure d.T, ∀i : Fin 4, ∀j : Fin 6, ∀z ∈ S,
      ‖spatialTestJet (fun y => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) j z‖ ≤ B ∧
      ‖fderiv ℝ (spatialTestJet
        (fun y => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) j) z‖ ≤ B := by
  obtain ⟨M, hM, hm⟩ := C.generatorCoefficient_law_norm_uniform H hlampos hi₀
  have h (i : Fin 4) := C.timeGaussianCoefficient_local_C3_budget ε hε S hS
    (C.generatorCoefficientVector i) (C.generatorCoefficientVector_measurable H i)
    (C.generatorCoefficientVector_integrable_occupation H i)
  choose B hB hb using (fun i => (h i).2)
  let K := ∑i : Fin 4, B i
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => hB i)
  have hBK (i : Fin 4) : B i ≤ K :=
    Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
  refine ⟨K*M, mul_nonneg hK hM, ?_⟩
  have hall := Filter.eventually_all.mpr hb
  filter_upwards [hall, hm] with t ht hmt
  intro i j z hz
  have hc := mul_le_mul (hBK i) (hmt i) (C.coefficientLawNorm_nonnegative _ t) hK
  exact ⟨((ht i j z hz).1).trans hc, ((ht i j z hz).2).trans hc⟩

/-- The preceding true third-derivative budget supplies one spatial
Lipschitz constant for all Hessian entries, uniformly in almost every
time on any compact convex set. No Hessian modulus is assumed. -/
theorem timeGaussianCoefficients_uniform_local_jet_lipschitz (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (S : Set (ℝ × ℝ)) (hS : IsCompact S) (hSc : Convex ℝ S) :
    ∃B : ℝ≥0, ∀ᵐt ∂compactTimeMeasure d.T, ∀i : Fin 4, ∀j : Fin 6,
      LipschitzOnWith B (spatialTestJet
        (fun y => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) j) S := by
  obtain ⟨B, hB, hb⟩ := C.timeGaussianCoefficients_uniform_local_C3_budget H hlampos hi₀ ε hε S hS
  refine ⟨⟨B, hB⟩, ?_⟩
  filter_upwards [hb, C.timeGaussianCoefficientVector_contDiff_three H ε hε] with t ht hr
  intro i j
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z _ => (spatialTestJet_contDiff_one_of_contDiff_three _ (hr i) j).differentiable
      (by norm_num) z) _ hSc
  intro z hz
  exact (ht i j z hz).2

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
