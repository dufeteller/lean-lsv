import LSV.SpatialGaussianQuotientC2Bounds
import LSV.Classical.WholeSpaceGaussianUniformLocalBudgets

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

theorem timeGaussianDensity_contDiff_two (ε : ℝ) (hε : 0 < ε)
    (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ 2 (fun z => C.timeGaussianDensity ε (t,z)) :=
  spatialGaussianLawDensity_contDiff_two (C.law t) (ε*(1+t)) (mul_pos hε (by linarith))

theorem timeGaussianCoefficient_contDiff_two (ε : ℝ) (hε : 0 < ε)
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f) (t : ℝ) (ht : 0 ≤ t)
    (hi : Integrable (fun z => f (t,z)) (C.law t : Measure (ℝ × ℝ))) :
    ContDiff ℝ 2 (fun z => C.timeGaussianCoefficient ε f (t,z)) :=
  spatialGaussianConditionalWeight_contDiff_two (C.law t) (ε*(1+t))
    (mul_pos hε (by linarith)) (fun z => f (t,z))
    (hf.comp (measurable_const.prodMk measurable_id)) hi

/-- Genuine spatial C2 regularity of the original averaged drift and
covariance, including the added heat covariance εI, on a common set of times. -/
theorem timeGaussianCoefficients_contDiff_two (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐt ∂compactTimeMeasure d.T,
      (∀i : Fin 3, ContDiff ℝ 2 (fun z => C.timeGaussianCovariance ε i (t,z))) ∧
      (∀i : Fin 2, ContDiff ℝ 2 (fun z => C.timeGaussianDrift ε i (t,z))) := by
  have hη : Measurable (fun w : ℝ × (ℝ × ℝ) => d.eta (w.1,w.2.2)^2) :=
    (d.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd)).pow_const 2
  have hb : Measurable (fun w : ℝ × (ℝ × ℝ) => d.b (w.1,w.2.2)) :=
    d.b_measurable.comp (measurable_fst.prodMk measurable_snd.snd)
  filter_upwards [C.coefficients_integrable_slices H, ae_restrict_mem measurableSet_Icc]
    with t hi ht
  have hA := C.timeGaussianCoefficient_contDiff_two ε hε _ (C.effectiveVariance_measurable H) t ht.1 hi.1
  have hM := C.timeGaussianCoefficient_contDiff_two ε hε _ (C.mixedCovariance_measurable H) t ht.1 hi.2.1
  have hE := C.timeGaussianCoefficient_contDiff_two ε hε _ hη t ht.1 hi.2.2.1
  have hB := C.timeGaussianCoefficient_contDiff_two ε hε _ hb t ht.1 hi.2.2.2
  constructor
  · intro i
    fin_cases i
    · exact hA.add contDiff_const
    · exact hM
    · exact hE.add contDiff_const
  · intro i
    fin_cases i
    · exact hA.neg.div_const 2
    · exact hB

/-- Local C2 bounds for a single actual averaged coefficient, linear in
its true slice L1 norm. That temporal budget is proved integrable. -/
theorem timeGaussianCoefficient_local_C2_budget (ε : ℝ) (hε : 0 < ε)
    (S : Set (ℝ × ℝ)) (hS : IsCompact S)
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (hi : Integrable f ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel C.law C.continuous)) :
    Integrable (C.coefficientLawNorm f) (compactTimeMeasure d.T) ∧
      ∃B : ℝ, 0 ≤ B ∧ ∀ᵐt ∂compactTimeMeasure d.T, ∀z ∈ S,
        ‖C.timeGaussianCoefficient ε f (t,z)‖ ≤ B*C.coefficientLawNorm f t ∧
        ‖fderiv ℝ (fun y => C.timeGaussianCoefficient ε f (t,y)) z‖ ≤ B*C.coefficientLawNorm f t ∧
        ‖fderiv ℝ (partialX (fun y => C.timeGaussianCoefficient ε f (t,y))) z‖ ≤ B*C.coefficientLawNorm f t ∧
        ‖fderiv ℝ (partialY (fun y => C.timeGaussianCoefficient ε f (t,y))) z‖ ≤ B*C.coefficientLawNorm f t := by
  obtain ⟨c, hc, hcb⟩ := C.timeGaussianDensity_uniform_compact_lower ε hε S hS
  obtain ⟨B, hB, hb⟩ := spatialGaussianConditionalWeight_uniform_C2_bound ε (ε*(1+d.T)) hε c hc
  refine ⟨C.coefficientLawNorm_integrable f hi, B, hB, ?_⟩
  filter_upwards [hi.ae_of_compProd, ae_restrict_mem measurableSet_Icc] with t hit ht
  intro z hz
  exact hb (C.law t) (ε*(1+t)) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    (fun y => f (t,y)) (hf.comp (measurable_const.prodMk measurable_id)) hit z (hcb t ht z hz)

/-- Uniform-in-time local C2 budgets for all four genuine averaged LSV
coefficients. The Gaussian factor moment already required by the G0
construction supplies the slice norms; no new moment or coefficient
derivative assumption is imposed. -/
theorem timeGaussianCoefficients_uniform_local_C2_budget (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0 < lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) (S : Set (ℝ × ℝ)) (hS : IsCompact S) :
    ∃B : ℝ, 0 ≤ B ∧ ∀ᵐt ∂compactTimeMeasure d.T, ∀i : Fin 4, ∀z ∈ S,
      ‖C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,z)‖ ≤ B ∧
      ‖fderiv ℝ (fun y => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) z‖ ≤ B ∧
      ‖fderiv ℝ (partialX (fun y => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y))) z‖ ≤ B ∧
      ‖fderiv ℝ (partialY (fun y => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y))) z‖ ≤ B := by
  obtain ⟨M, hM, hm⟩ := C.generatorCoefficient_law_norm_uniform H hlampos hi₀
  have h (i : Fin 4) := C.timeGaussianCoefficient_local_C2_budget ε hε S hS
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
  intro i z hz
  have hc := mul_le_mul (hBK i) (hmt i) (C.coefficientLawNorm_nonnegative _ t) hK
  exact ⟨((ht i z hz).1).trans hc, ((ht i z hz).2.1).trans hc,
    ((ht i z hz).2.2.1).trans hc, ((ht i z hz).2.2.2).trans hc⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
