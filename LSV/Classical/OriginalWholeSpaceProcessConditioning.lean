import LSV.Classical.OriginalWholeSpaceConditionalExpectation
import LSV.ConditionalExpectationLawTransport

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Transport the actual conditional moment of the constructed density to
any measurable process with precisely its marginal laws. This intermediate
transport lemma does not construct that process: superposition remains a
separate obligation. No conditional expectation or variance integrability
is supplied in the hypotheses; both come from the same curve C. -/
theorem WholeSpaceDensityCurve.process_conditional_expectation
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℝ→Ω→ℝ×ℝ) (hZ : ∀t,Measurable (Z t))
    (hLaw : ∀t∈Icc 0 d.T,μ.map (Z t)=(C.law t:Measure (ℝ×ℝ))) :
    ∀ᵐt∂compactTimeMeasure d.T,
      Integrable (fun ω=>Real.exp (d.ell (t,Z t ω))) μ ∧
      Integrable (fun ω=>d.wholeSpaceConditionalMoment C.density (t,(Z t ω).1)) μ ∧
      (fun ω=>d.wholeSpaceConditionalMoment C.density (t,(Z t ω).1))=ᵐ[μ]
        μ[fun ω=>Real.exp (d.ell (t,Z t ω))|
          MeasurableSpace.comap (fun ω=>(Z t ω).1) inferInstance] := by
  have htime : ∀ᵐt∂compactTimeMeasure d.T,t∈Icc 0 d.T:=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [C.conditional_expectation hlampos hi₀,htime] with t ht htmem
  have hVm : Measurable (fun z : ℝ×ℝ=>Real.exp (d.ell (t,z))):=
    d.ell_measurable.exp.comp (measurable_const.prodMk measurable_id)
  have hMm : Measurable (fun x=>d.wholeSpaceConditionalMoment C.density (t,x)):=
    Calibration.completedConditionalMoment_measurable (ν:=(volume:Measure ℝ))
      (fun z : ℝ×ℝ=>C.density (t,z)) (fun z=>Real.exp (d.ell (t,z)))
      (C.measurable.comp (measurable_const.prodMk measurable_id)) hVm
  have hVi : Integrable (fun ω=>Real.exp (d.ell (t,Z t ω))) μ := by
    apply (integrable_map_measure hVm.aestronglyMeasurable (hZ t).aemeasurable).mp
    rw [hLaw t htmem]
    exact ht.1
  have hMi : Integrable (fun ω=>d.wholeSpaceConditionalMoment C.density (t,(Z t ω).1)) μ := by
    apply (integrable_map_measure (hMm.comp measurable_fst).aestronglyMeasurable
      (hZ t).aemeasurable).mp
    rw [hLaw t htmem]
    exact ht.2.1
  exact ⟨hVi,hMi,conditionalExpectation_of_pair_law μ (C.law t:Measure (ℝ×ℝ))
    (Z t) (hZ t) (hLaw t htmem) (fun z=>Real.exp (d.ell (t,z)))
    (fun x=>d.wholeSpaceConditionalMoment C.density (t,x)) hVm hMm ht.1 ht.2.1 ht.2.2⟩

end OriginalLSVCoefficientValues
end
end LSV
