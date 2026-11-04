import LSV.Classical.WholeSpaceTimeGaussianRegularization
import LSV.SpatialGaussianLawC1
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

theorem timeGaussianDensity_contDiff_one (ε : ℝ) (hε : 0<ε)
    (t : ℝ) (ht : 0≤t) : ContDiff ℝ 1 (fun z=>C.timeGaussianDensity ε (t,z)) :=
  spatialGaussianLawDensity_contDiff_one (C.law t) (ε*(1+t)) (mul_pos hε (by linarith))

theorem timeGaussianCoefficient_contDiff_one (ε : ℝ) (hε : 0<ε)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f) (t : ℝ) (ht : 0≤t)
    (hi : Integrable (fun z=>f (t,z)) (C.law t : Measure (ℝ×ℝ))) :
    ContDiff ℝ 1 (fun z=>C.timeGaussianCoefficient ε f (t,z)) :=
  spatialGaussianConditionalWeight_contDiff_one (C.law t) (ε*(1+t)) (mul_pos hε (by linarith))
    (fun z=>f (t,z)) (hf.comp (measurable_const.prodMk measurable_id)) hi

/-- The regularised coefficients are genuinely spatially C¹ at the same
full-measure set of times. The exceptional sections come only from the
original coefficient's proved occupation integrability. -/
theorem timeGaussianCoefficients_contDiff_one (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐ t ∂compactTimeMeasure d.T,
      (∀i : Fin 3,ContDiff ℝ 1 (fun z=>C.timeGaussianCovariance ε i (t,z))) ∧
      (∀i : Fin 2,ContDiff ℝ 1 (fun z=>C.timeGaussianDrift ε i (t,z))) := by
  have hη : Measurable (fun w : ℝ×(ℝ×ℝ)=>d.eta (w.1,w.2.2)^2):=
    (d.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd)).pow_const 2
  have hb : Measurable (fun w : ℝ×(ℝ×ℝ)=>d.b (w.1,w.2.2)):=
    d.b_measurable.comp (measurable_fst.prodMk measurable_snd.snd)
  filter_upwards [C.coefficients_integrable_slices H,ae_restrict_mem measurableSet_Icc]
    with t hi ht
  have hA:=C.timeGaussianCoefficient_contDiff_one ε hε _ (C.effectiveVariance_measurable H) t ht.1 hi.1
  have hM:=C.timeGaussianCoefficient_contDiff_one ε hε _ (C.mixedCovariance_measurable H) t ht.1 hi.2.1
  have hE:=C.timeGaussianCoefficient_contDiff_one ε hε _ hη t ht.1 hi.2.2.1
  have hB:=C.timeGaussianCoefficient_contDiff_one ε hε _ hb t ht.1 hi.2.2.2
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

/-- Local spatial Lipschitzness is a proved consequence. This theorem
makes no claim of a uniform-in-time Lipschitz constant. -/
theorem timeGaussianCoefficients_locallyLipschitz (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐ t ∂compactTimeMeasure d.T,
      (∀i : Fin 3,LocallyLipschitz (fun z=>C.timeGaussianCovariance ε i (t,z))) ∧
      (∀i : Fin 2,LocallyLipschitz (fun z=>C.timeGaussianDrift ε i (t,z))) := by
  filter_upwards [C.timeGaussianCoefficients_contDiff_one H ε hε] with t ht
  exact ⟨fun i=>(ht.1 i).locallyLipschitz,fun i=>(ht.2 i).locallyLipschitz⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
