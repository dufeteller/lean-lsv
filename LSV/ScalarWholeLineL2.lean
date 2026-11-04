import LSV.ScalarWholeLineIntegratedEquation
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A bounded probability density has squared integral bounded by its
essential supremum. No integrability of the spatial coordinate is used. -/
theorem probability_density_square_bound (p : ℝ → ℝ) (hp : Measurable p)
    (hpos : ∀ x, 0 ≤ p x) (hi : Integrable p) (hm : (∫ x, p x) = 1)
    (B : ℝ) (hb : ∀ᵐ x ∂volume, p x ≤ B) :
    Integrable (fun x => p x ^ 2) ∧ (∫ x, p x ^ 2) ≤ B := by
  have hdom : ∀ᵐ x ∂volume, ‖p x ^ 2‖ ≤ B * p x := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (hpos x)]
  have hs : Integrable (fun x => p x ^ 2) :=
    (hi.const_mul B).mono' (hp.pow_const 2).aestronglyMeasurable hdom
  refine ⟨hs, ?_⟩
  have hle := integral_mono_ae hs (hi.const_mul B)
    (hdom.mono (fun x hx => by simpa only [norm_pow, Real.norm_eq_abs, sq_abs] using hx))
  simpa only [integral_const_mul, hm, mul_one] using hle

/-- The score-derived envelope is integrable at the singular initial time.
The value assigned at zero is irrelevant to this Lebesgue integral. -/
theorem scalar_density_envelope_integrable (T C : ℝ) (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ => 1 + C * (1 + (1/t)^((1:ℝ)/2))) (Ioc 0 T) := by
  change Integrable (fun t : ℝ => 1 + C * (1 + (1/t)^((1:ℝ)/2)))
    (volume.restrict (Ioc 0 T))
  have hr : IntegrableOn (fun t : ℝ => t ^ (-((1:ℝ)/2))) (Ioc 0 T) := by
    have hh := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := T)
      (r := -((1:ℝ)/2)) (by norm_num)
    rwa [intervalIntegrable_iff, uIoc_of_le hT] at hh
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Ioc 0 T)) :=
    integrable_const _
  have hsum : Integrable (fun t : ℝ => 1 + C * (1 + t ^ (-((1:ℝ)/2))))
      (volume.restrict (Ioc 0 T)) := h1.add ((h1.add hr).const_mul C)
  simpa only [one_div, Real.rpow_neg_eq_inv_rpow] using hsum

/-- Fubini and the integrable t^(-1/2) envelope give L2 on the full
positive-time cylinder, not just away from time zero. The assumptions
refer to positive slices only and allow a singular initial probability. -/
theorem scalar_density_memLp_two (p : ℝ × ℝ → ℝ) (hp : Measurable p)
    (hpos : ∀ z, 0 ≤ p z) (T C : ℝ) (hT : 0 ≤ T)
    (hslice : ∀ t ∈ Ioc 0 T, Integrable (fun x => p (t,x)) ∧
      (∫ x, p (t,x)) = 1 ∧
      (∀ᵐ x ∂volume, p (t,x) ≤ 1 + C * (1 + (1/t)^((1:ℝ)/2)))) :
    MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume) := by
  let B := fun t : ℝ => 1 + C * (1 + (1/t)^((1:ℝ)/2))
  have hs (t : ℝ) (ht : t ∈ Ioc 0 T) :
      Integrable (fun x => p (t,x)^2) ∧ (∫ x, p (t,x)^2) ≤ B t :=
    probability_density_square_bound _ (hp.comp (measurable_const.prodMk measurable_id))
      (fun x => hpos (t,x)) (hslice t ht).1 (hslice t ht).2.1 _ (hslice t ht).2.2
  apply (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hp.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hs t ht).1
  · have hm : StronglyMeasurable (fun t => ∫ x, ‖p (t,x)^2‖) :=
      (hp.pow_const 2).stronglyMeasurable.norm.integral_prod_right'
    apply (scalar_density_envelope_integrable T C hT).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => norm_nonneg (p (t,x)^2)))]
    simpa only [norm_pow, Real.norm_eq_abs, sq_abs] using (hs t ht).2

/-- The actual coefficient flux inherits the same L2 budget. Its bound
is a hypothesis on the coefficient, not on the unknown solution. -/
theorem scalar_density_flux_memLp_two (p a : ℝ × ℝ → ℝ)
    (T B : ℝ)
    (hp : MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (ha : Measurable a)
    (hb : ∀ t ∈ Ioc 0 T, ∀ x, |a (t,x)| ≤ B) :
    MemLp (fun z => a z * p z) 2 ((volume.restrict (Ioc 0 T)).prod volume) := by
  have hba : ∀ᵐ z ∂((volume.restrict (Ioc 0 T)).prod volume), |a z| ≤ B := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le (continuous_abs.measurable.comp ha) measurable_const)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ae_of_all _ (hb t ht)
  apply hp.of_le_mul (ha.aestronglyMeasurable.mul hp.aestronglyMeasurable) (c := B)
  filter_upwards [hba] with z hz
  change ‖a z * p z‖ ≤ B * ‖p z‖
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

namespace OriginalLSVCoefficientValues

/-- L2 is obtained for the very density constructed from the original
coefficients and initial probability. It is not supplied as an additional
solution-class assumption. All earlier convergence and equation conclusions
are retained for this same density and curve. -/
theorem scalarCenteredLaw_exists_L2_density_curve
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
  obtain ⟨q, hq, hzero, p, hp, hpos, C, hC, hslice, σ, hσ, hlim, heq⟩ :=
    d.scalarCenteredLaw_exists_integrated_density_curve hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
  have hL2 : MemLp p 2 ((volume.restrict (Ioc 0 d.T)).prod volume) :=
    scalar_density_memLp_two p hp hpos d.T C hT.le (fun t ht => (hslice t ht).2)
  refine ⟨q, hq, hzero, p, hp, hpos, C, hC, hslice, hL2, ?_, σ, hσ, hlim, heq⟩
  apply scalar_density_flux_memLp_two p d.a d.T d.amax hL2 d.a_measurable
  intro t ht x
  rw [abs_of_pos (d.amin_pos.trans_le (d.a_bounds t ⟨ht.1.le, ht.2⟩ x).1)]
  exact (d.a_bounds t ⟨ht.1.le, ht.2⟩ x).2

end OriginalLSVCoefficientValues
end
end LSV
