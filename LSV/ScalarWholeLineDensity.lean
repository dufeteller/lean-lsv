import LSV.ScalarWholeLineLimitEquation
import LSV.ScalarDensityFromScore
import LSV.NarrowLimitDomination
import LSV.NarrowCurveMeasurableDensity

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The first-score estimate yields Lebesgue domination of every narrow
limit at positive times. The constant is chosen before the initial law,
the limiting curve, and the subsequence. -/
theorem scalarCenteredLaw_limit_uniform_volume_bound
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (K : ℝ) (hK : 0 ≤ K) (D DD : ℝ × ℝ → ℝ) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, ∀ hlam : 0 ≤ lam,
      ∀ μ₀ : ProbabilityMeasure (ℝ × ℝ), ∀ q : ℝ → ProbabilityMeasure ℝ,
      ∀ σ : ℕ → ℕ,
      (∀ t ∈ Ioc 0 d.T, Tendsto
        (fun n => d.scalarCenteredTimeLaw hT (σ n) lam hlam μ₀ t) atTop (𝓝 (q t))) →
      ∀ t ∈ Ioc 0 d.T,
        (q t : Measure ℝ) ≤ ENNReal.ofReal (1 + C * (1 + (1/t)^((1:ℝ)/2))) • volume := by
  obtain ⟨C, hC, hbound⟩ := d.scalarCenteredLaw_uniform_volume_bound hT K hK D DD hD hDD hb hsec
  refine ⟨C, hC, ?_⟩
  intro lam hlam μ₀ q σ hlim t ht
  letI : (ENNReal.ofReal (1 + C * (1 + (1/t)^((1:ℝ)/2))) • (volume : Measure ℝ)).OuterRegular :=
    Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  apply probability_narrow_limit_le_measure
    (fun n => d.scalarCenteredTimeLaw hT (σ n) lam hlam μ₀ t) (q t) (hlim t ht)
  intro n
  rw [d.scalarCenteredTimeLaw_of_mem hT (σ n) lam hlam μ₀ t ⟨ht.1.le, ht.2⟩]
  exact hbound (σ n) lam hlam μ₀ t ht

/-- A jointly Borel density for the SAME whole-line scalar weak curve.
All positive-time slices have mass one and the inherited density bound.
The initial probability may be singular; no moment is required. The
subsequence, initial trace and original scalar equation are kept together.
This does not claim strict positivity or identification with an SDE. -/
theorem scalarCenteredLaw_exists_whole_line_density_curve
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
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ f : ℝ →ᵇ ℝ, TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T) =>
          ∫ x, f x ∂(d.scalarCenteredLaw hT (σ n) lam hlam μ₀ t t.property : Measure ℝ))
        (fun t => ∫ x, f x ∂(q t : Measure ℝ)) atTop) ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ β β' : ℝ → ℝ, ∀ Kβ : NNReal, LipschitzWith Kβ β → Continuous β' →
      (∀ t, HasDerivAt β (β' t) t) → β d.T = 0 →
      (∫ t in Icc 0 d.T, β' t * (∫ x, f x ∂(q t : Measure ℝ))) +
      (∫ t in Icc 0 d.T, β t * (∫ x, d.a (t,x)/2 * (deriv (deriv f) x - deriv f x)
        ∂(q t : Measure ℝ))) + β 0 * (∫ x, f x ∂(q 0 : Measure ℝ)) = 0 := by
  obtain ⟨q, hq, hzero, σ, hσ, htests, heq⟩ :=
    d.scalarCenteredLaw_exists_whole_line_weak_curve hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
  obtain ⟨C, hC, hbound⟩ := d.scalarCenteredLaw_limit_uniform_volume_bound hT K hK D DD hD hDD hb hsec
  have hlim : ∀ t ∈ Ioc 0 d.T, Tendsto
      (fun n => d.scalarCenteredTimeLaw hT (σ n) lam hlam μ₀ t) atTop (𝓝 (q t)) := by
    intro t ht
    simp_rw [d.scalarCenteredTimeLaw_of_mem hT _ lam hlam μ₀ t ⟨ht.1.le, ht.2⟩]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      (fun f => (htests f).tendsto_at ⟨t, ht.1.le, ht.2⟩)
  have hdom := hbound lam hlam μ₀ q σ hlim
  obtain ⟨p, hp, hpos, hdensity⟩ := narrowContinuousCurve_measurable_density q hq
  refine ⟨q, hq, hzero, p, hp, hpos, C, hC, ?_, σ, hσ, htests, heq⟩
  intro t ht
  have hac : (q t : Measure ℝ) ≪ volume :=
    (Measure.absolutelyContinuous_of_le (hdom t ht)).trans Measure.smul_absolutelyContinuous
  have he := hdensity t hac
  have hp' : Measurable (fun x => p (t,x)) := hp.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hi, hm⟩ := probability_density_integrable_mass (q t) _ hp' (fun x => hpos (t,x)) he
  refine ⟨he, hi, hm, ?_⟩
  have hn : 0 ≤ 1 + C * (1 + (1/t)^((1:ℝ)/2)) :=
    add_nonneg zero_le_one (mul_nonneg hC.le
      (add_nonneg zero_le_one (Real.rpow_nonneg (div_nonneg zero_le_one ht.1.le) _)))
  exact probability_density_ae_le (q t) _ hp' he _ hn (hdom t ht)

end OriginalLSVCoefficientValues
end
end LSV
