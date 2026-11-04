import LSV.ScalarWholeLineL2
import LSV.ScalarResolventDensityDerivatives

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The very same scalar curve, density, initial trace and common subsequence
now carry the first and second weak derivatives of their resolvent. Their
L2 regularity is deduced from the proved density bounds at every positive
time. No resolvent equation, derivative field or density bound is supplied
as an extra input to the original-coefficient construction. -/
theorem scalarCenteredLaw_exists_resolvent_density_curve
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x))) :
    ∃ q : ℝ → ProbabilityMeasure ℝ, Continuous q ∧ q 0 = μ₀.map Prod.fst ∧
      ∃ p : ℝ × ℝ → ℝ, Measurable p ∧ (∀ z, 0 ≤ p z) ∧
      ∃ C : ℝ, 0 < C ∧
      (∀ t ∈ Ioc 0 d.T,
        volume.withDensity (fun x => ENNReal.ofReal (p (t,x))) = (q t : Measure ℝ) ∧
        Integrable (fun x => p (t,x)) ∧ (∫ x, p (t,x)) = 1 ∧
        (∀ᵐ x ∂volume, p (t,x) ≤ 1 + C * (1 + (1/t)^((1:ℝ)/2)))) ∧
      MemLp p 2 ((volume.restrict (Ioc 0 d.T)).prod volume) ∧
      MemLp (fun z => d.a z * p z) 2 ((volume.restrict (Ioc 0 d.T)).prod volume) ∧
      (∀ t ∈ Ioc 0 d.T,
        HasWeakScalarDerivative (scalarResolventPotential (q t)) (scalarResolventPotentialGradient (q t)) ∧
        HasWeakScalarDerivative (scalarResolventPotentialGradient (q t))
          (fun x => scalarResolventPotential (q t) x-p (t,x)) ∧
        MemLp (scalarResolventPotential (q t)) 2 volume ∧
        MemLp (scalarResolventPotentialGradient (q t)) 2 volume ∧
        MemLp (fun x => scalarResolventPotential (q t) x-p (t,x)) 2 volume) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ f : ℝ →ᵇ ℝ, TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T) =>
          ∫ x, f x ∂(d.scalarCenteredLaw hT (σ n) lam hlam μ₀ t t.property : Measure ℝ))
        (fun t => ∫ x, f x ∂(q t : Measure ℝ)) atTop) ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t ∈ Icc 0 d.T,
      (∫ x, f x ∂(q t : Measure ℝ)) = (∫ x, f x ∂(μ₀.map Prod.fst : Measure ℝ)) +
        ∫ s in 0..t, (∫ x, d.a (s,x)/2 * (deriv (deriv f) x - deriv f x)
          ∂(q s : Measure ℝ)) := by
  obtain ⟨q, hq, hzero, p, hp, hpos, C, hC, hslice, hL2, hflux, σ, hσ, hlim, heq⟩ :=
    d.scalarCenteredLaw_exists_L2_density_curve hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
  refine ⟨q, hq, hzero, p, hp, hpos, C, hC, hslice, hL2, hflux, ?_, σ, hσ, hlim, heq⟩
  intro t ht
  obtain ⟨hden, hint, hmass, hbound⟩ := hslice t ht
  have hpt : Measurable (fun x => p (t,x)) :=
    hp.comp (measurable_const.prodMk measurable_id)
  have hs := probability_density_square_bound (fun x => p (t,x)) hpt
    (fun x => hpos (t,x)) hint hmass (1+C*(1+(1/t)^((1:ℝ)/2))) hbound
  have hp2 : MemLp (fun x => p (t,x)) 2 volume :=
    (memLp_two_iff_integrable_sq hpt.aestronglyMeasurable).mpr hs.1
  exact scalarResolventDensity_H2 (q t) (fun x => p (t,x)) hpt
    (fun x => hpos (t,x)) hint hp2 hden

end OriginalLSVCoefficientValues
end
end LSV
