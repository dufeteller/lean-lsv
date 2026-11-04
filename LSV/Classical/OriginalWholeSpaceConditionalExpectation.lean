import LSV.CompletedConditionalExpectation
import LSV.Classical.OriginalWholeSpaceConditionalMoment
import LSV.Classical.OriginalWholeSpaceLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The very same Borel completed quotient used in the nonlinear flux is
the genuine conditional expectation under almost every time marginal of
the constructed joint curve. Variance integrability is derived from the
original factor moment, not supplied as an independent assumption. -/
theorem WholeSpaceDensityCurve.conditional_expectation
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ))) :
    ∀ᵐt∂compactTimeMeasure d.T,
      Integrable (fun z : ℝ×ℝ=>Real.exp (d.ell (t,z))) (C.law t:Measure (ℝ×ℝ)) ∧
      Integrable (fun z : ℝ×ℝ=>d.wholeSpaceConditionalMoment C.density (t,z.1))
        (C.law t:Measure (ℝ×ℝ)) ∧
      (fun z : ℝ×ℝ=>d.wholeSpaceConditionalMoment C.density (t,z.1))=ᵐ[(C.law t:Measure (ℝ×ℝ))]
        (C.law t:Measure (ℝ×ℝ))[fun z=>Real.exp (d.ell (t,z))|
          MeasurableSpace.comap (Prod.fst : ℝ×ℝ→ℝ) inferInstance] := by
  have hVi:=(d.periodicEntropyFamily_weighted_products_tendsto hT lam hlampos μ₀ hi₀
    C.subsequence C.strictMono C.density C.integrable C.strong_density 0 1).1
  simp only [pow_one] at hVi
  filter_upwards [C.density_slices,C.integrable.prod_right_ae,hVi.prod_right_ae] with t ht hpi hvi
  let P:=fun z : ℝ×ℝ=>C.density (t,z)
  let V:=fun z : ℝ×ℝ=>Real.exp (d.ell (t,z))
  have hPm : Measurable P:=C.measurable.comp (measurable_const.prodMk measurable_id)
  have hVm : Measurable V:=d.ell_measurable.exp.comp (measurable_const.prodMk measurable_id)
  have hPi : Integrable P ((volume:Measure ℝ).prod (volume:Measure ℝ)):=by
    simpa only [←Measure.volume_eq_prod] using hpi
  have hVPi : Integrable (fun z=>V z*P z) ((volume:Measure ℝ).prod (volume:Measure ℝ)):=by
    simpa [←Measure.volume_eq_prod,primitiveWeight,P,V] using hvi
  have hP0 : ∀z,0≤P z:=fun z=>C.nonnegative (t,z)
  have hV0 : ∀z,0<V z:=fun _=>Real.exp_pos _
  have hi:=Calibration.completedConditionalMoment_law_integrability P V hPm hVm hPi hP0 hV0 hVPi
  have he:=Calibration.completedConditionalMoment_condExp P V hPm hVm hPi hP0 hV0 hVPi
  have hM : (fun z : ℝ×ℝ=>d.wholeSpaceConditionalMoment C.density (t,z.1))=
      (fun z=>Calibration.completedConditionalMoment (ν:=(volume:Measure ℝ)) P V z.1):=rfl
  rw [ht,hM]
  simpa only [←Measure.volume_eq_prod] using And.intro hi.1 (And.intro hi.2 he)

end OriginalLSVCoefficientValues
end
end LSV
