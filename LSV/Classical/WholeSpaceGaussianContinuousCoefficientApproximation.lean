import LSV.Classical.WholeSpaceGaussianOccupationContraction
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Choose a continuous compactly supported approximation before all
smoothing parameters, exit radii and dominated path laws. Its occupation
error remains uniformly small after averaging and killing. The original
coefficient is only required to be Borel and occupation-integrable. -/
theorem occupation_exists_continuous_uniform_smoothed_approximation
    (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f)
    (hfi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (δ : ℝ) (hδ : 0<δ) :
    ∃g : ℝ×(ℝ×ℝ)→ℝ, Continuous g ∧ HasCompactSupport g ∧
      Integrable g ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) ∧
      (∫w,|f w-g w| ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))≤δ ∧
      ∀ε:ℝ,0<ε→
        let D := fun w=>C.timeGaussianCoefficient ε f w-C.timeGaussianCoefficient ε g w
        (Integrable D ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
          (C.timeGaussianLaw ε) (C.timeGaussianLaw_continuous ε)) ∧
          (∫w,|D w| ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
            (C.timeGaussianLaw ε) (C.timeGaussianLaw_continuous ε)))≤δ) ∧
        ∀(P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R:ℝ),
          (∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T P R s≤
            (C.timeGaussianLaw ε s.1:Measure (ℝ×ℝ)))→∀t:Icc (0:ℝ) d.T,
          Integrable D (planarKilledOccupation d.T hT.le P R t) ∧
            (∫w,|D w| ∂planarKilledOccupation d.T hT.le P R t)≤δ := by
  obtain ⟨g,hgc,hgerr,hgm,hgi⟩ := hfi.exists_hasCompactSupport_integral_sub_le hδ
  have herr : (∫w,|f w-g w| ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))≤δ := by
    simpa only [Real.norm_eq_abs] using hgerr
  refine ⟨g,hgm,hgc,hgi,herr,?_⟩
  intro ε hε
  obtain ⟨hi,hb⟩ := C.timeGaussianCoefficient_occupation_contraction ε hε f g hf hgm.measurable hfi hgi
  refine ⟨⟨hi,hb.trans herr⟩,?_⟩
  intro P R hd t
  have hdom := C.timeGaussianKilledOccupation_le ε P R hd t
  exact ⟨hi.mono_measure hdom,
    (integral_mono_measure hdom (ae_of_all _ (fun _=>abs_nonneg _)) hi.abs).trans (hb.trans herr)⟩

/-- Each of the four actual nonlinear LSV coefficients admits the same
uniform continuous approximation, from its established original flux
budget. No regularity assumption on the conditional quotient is added. -/
theorem generatorCoefficient_exists_continuous_uniform_smoothed_approximation
    (H : WholeSpaceGeneratorFluxes C) (i:Fin 4) (δ:ℝ) (hδ:0<δ) :
    ∃g : ℝ×(ℝ×ℝ)→ℝ, Continuous g ∧ HasCompactSupport g ∧
      (∫w,|C.generatorCoefficientVector i w-g w|
        ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))≤δ ∧
      ∀(ε:ℝ),0<ε→∀(P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R:ℝ),
        (∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T P R s≤
          (C.timeGaussianLaw ε s.1:Measure (ℝ×ℝ)))→∀t:Icc (0:ℝ) d.T,
          (∫w,|C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) w-
            C.timeGaussianCoefficient ε g w| ∂planarKilledOccupation d.T hT.le P R t)≤δ := by
  obtain ⟨g,hg,hgc,_,herr,happrox⟩ := C.occupation_exists_continuous_uniform_smoothed_approximation
    (C.generatorCoefficientVector i) (C.generatorCoefficientVector_measurable H i)
      (C.generatorCoefficientVector_integrable_occupation H i) δ hδ
  exact ⟨g,hg,hgc,herr,fun ε hε P R hd t=>(happrox ε hε).2 P R hd t |>.2⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
