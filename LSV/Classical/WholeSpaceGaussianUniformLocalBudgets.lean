import LSV.Classical.WholeSpaceUniformCoefficientMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Uniform-in-time local bounds for the values and actual Fréchet
derivatives of all four regularised coefficients in the G0 branch. The
common Gaussian moment and all coefficient moments are derived from C. -/
theorem timeGaussianCoefficients_uniform_local_C1_budget (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (S : Set (ℝ×ℝ)) (hS : IsCompact S) :
    ∃B : ℝ,0≤B ∧ ∀ᵐt∂compactTimeMeasure d.T,∀i : Fin 4,∀z∈S,
      ‖C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,z)‖≤B ∧
      ‖fderiv ℝ (fun y=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) z‖≤B := by
  obtain ⟨M,hM,hm⟩:=C.generatorCoefficient_law_norm_uniform H hlampos hi₀
  have h (i : Fin 4):=C.timeGaussianCoefficient_local_C1_budget ε hε S hS
    (C.generatorCoefficientVector i) (C.generatorCoefficientVector_measurable H i)
    (C.generatorCoefficientVector_integrable_occupation H i)
  choose B hB hb using (fun i=>(h i).2)
  let K:=∑i : Fin 4,B i
  have hK : 0≤K:=Finset.sum_nonneg (fun i _=>hB i)
  have hBK (i : Fin 4) : B i≤K:=
    Finset.single_le_sum (fun j _=>hB j) (Finset.mem_univ i)
  refine ⟨K*M,mul_nonneg hK hM,?_⟩
  have hall := Filter.eventually_all.mpr hb
  filter_upwards [hall,hm] with t ht hmt
  intro i z hz
  have hc:=mul_le_mul (hBK i) (hmt i)
    (C.coefficientLawNorm_nonnegative _ t) hK
  exact ⟨((ht i z hz).1).trans hc,((ht i z hz).2).trans hc⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
