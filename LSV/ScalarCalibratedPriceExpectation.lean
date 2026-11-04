import LSV.ScalarExponentialConservation

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The Gaussian moment estimate and the original weak scalar equation
give price expectation conservation, with only E[exp(X0)] finite. The
Gaussian representative may differ from the original coefficient on
exceptional time sections; the PDE still uses the original coefficient. -/
theorem scalar_gaussian_price_expectation
    (q : ℝ→ProbabilityMeasure ℝ) (a aRep : ℝ×ℝ→ℝ) (T A : ℝ)
    (hT : 0≤T) (ha : Measurable a) (hA : 0≤A)
    (hab : ∀t∈Icc 0 T,∀x,|a (t,x)|≤A)
    (H : HasScalarScoreDensityCurve q a T)
    (HG : HasPositiveGaussianMixtureCurve q aRep T)
    (hi₀ : Integrable Real.exp (q 0:Measure ℝ)) :
    ∀t∈Icc 0 T,Integrable Real.exp (q t:Measure ℝ) ∧
      (∫x,Real.exp x ∂(q t:Measure ℝ))=(∫x,Real.exp x ∂(q 0:Measure ℝ)) := by
  obtain ⟨C,hC,hbound⟩:=HG.uniform_exp_moment hT 1 (by simpa only [one_mul] using hi₀)
  simp only [one_mul] at hbound
  obtain ⟨hq,p,hp,hp0,B,hB,hps,heq⟩:=H
  have hcons:=scalar_exponential_conservation q hq a ha T A C hA hC hab
    (fun t ht=>(hbound t ht).1) (fun t ht=>(hbound t ht).2) heq
  exact fun t ht=>⟨(hbound t ht).1,hcons t ht⟩

end
end LSV
