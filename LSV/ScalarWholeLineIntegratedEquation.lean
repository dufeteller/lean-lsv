import LSV.ScalarWholeLineDensity
import LSV.ContinuousWeakTimeEquation
import LSV.SelectedEntropyDistribution

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Integrability of the actual scalar generator pairing follows from
the bounded coefficient and probability mass, without an initial moment. -/
theorem scalar_generator_pairing_integrable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (T B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, |a (t,x)| ≤ B)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    IntegrableOn (fun t => ∫ x, a (t,x)/2 * (deriv (deriv f) x - deriv f x)
      ∂(q t : Measure ℝ)) (Icc 0 T) := by
  let G := fun x => deriv (deriv f) x - deriv f x
  have hf₁ : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hf₂ : ContDiff ℝ ∞ (deriv (deriv f)) := hf₁.deriv'
  have hGc : Continuous G := hf₂.continuous.sub hf₁.continuous
  have hGk : HasCompactSupport G := hk.deriv.deriv.sub hk.deriv
  obtain ⟨C, hC⟩ := hGc.bounded_above_of_compact_support hGk
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hm := scalar_narrow_pairing_measurable q hq
    (fun z => a z/2 * G z.2) ((ha.div_const 2).mul (hGc.measurable.comp measurable_snd))
  apply (integrable_const (B/2*C)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hh := norm_integral_le_of_norm_le_const (μ := (q t : Measure ℝ))
    (f := fun x => a (t,x)/2 * G x) (C := B/2*C) (ae_of_all _ (fun x => by
      rw [norm_mul, norm_div, Real.norm_eq_abs, show ‖(2:ℝ)‖ = 2 by norm_num]
      exact mul_le_mul (div_le_div_of_nonneg_right (hb t ht x) (by norm_num))
        (hC x) (norm_nonneg _) (div_nonneg hB (by norm_num))))
  simpa using hh

/-- The scalar equation in time-test form gives its integral identity at
every time, using only narrow continuity and a bounded Borel coefficient. -/
theorem scalar_continuous_weak_equation_integrated
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (T B : ℝ) (hT : 0 < T) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, |a (t,x)| ≤ B)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hw : ∀ β β' : ℝ → ℝ, ∀ Kβ : NNReal, LipschitzWith Kβ β → Continuous β' →
      (∀ t, HasDerivAt β (β' t) t) → β T = 0 →
      (∫ t in Icc 0 T, β' t * (∫ x, f x ∂(q t : Measure ℝ))) +
      (∫ t in Icc 0 T, β t * (∫ x, a (t,x)/2 * (deriv (deriv f) x - deriv f x)
        ∂(q t : Measure ℝ))) + β 0 * (∫ x, f x ∂(q 0 : Measure ℝ)) = 0) :
    ∀ t ∈ Icc 0 T,
      (∫ x, f x ∂(q t : Measure ℝ)) = (∫ x, f x ∂(q 0 : Measure ℝ)) +
        ∫ s in 0..t, (∫ x, a (s,x)/2 * (deriv (deriv f) x - deriv f x)
          ∂(q s : Measure ℝ)) := by
  let m := fun t => ∫ x, f x ∂(q t : Measure ℝ)
  let g := fun t => ∫ x, a (t,x)/2 * (deriv (deriv f) x - deriv f x) ∂(q t : Measure ℝ)
  obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hk
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous Cf hCf
  have hm : Continuous m := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp hq
  have hg : IntervalIntegrable g volume 0 T := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    exact scalar_generator_pairing_integrable q hq a ha T B hB hb f hf hk
  apply continuous_weak_time_integral m g 0 T hT hm.continuousOn hg
  intro φ hs
  obtain ⟨Kφ, hKφ⟩ := scalarCompactTest_lipschitz φ
  have hφ0 : φ 0 = 0 := Function.notMem_support.mp
    (fun hh => (lt_irrefl 0) (hs (subset_closure hh)).1)
  have hφT : φ T = 0 := Function.notMem_support.mp
    (fun hh => (lt_irrefl T) (hs (subset_closure hh)).2)
  have hh := hw φ (deriv (φ : ℝ → ℝ)) Kφ hKφ
    (φ.property.1.continuous_deriv (by simp))
    (fun t => (φ.property.1.differentiable (by simp) t).hasDerivAt) hφT
  have hleft : (∫ t in Icc 0 T, deriv (φ : ℝ → ℝ) t * m t) =
      ∫ t, m t * deriv (φ : ℝ → ℝ) t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro t ht
      have hn : t ∉ tsupport (φ : ℝ → ℝ) := fun hh => ht (Ioo_subset_Icc_self (hs hh))
      rw [deriv_of_notMem_tsupport hn, zero_mul])]
    exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
  have hright : (∫ t in Icc 0 T, φ t * g t) = ∫ t, g t * φ t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro t ht
      have hn : φ t = 0 := Function.notMem_support.mp
        (fun hh => ht (Ioo_subset_Icc_self (hs (subset_closure hh))))
      rw [hn, zero_mul])]
    exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
  change (∫ t in Icc 0 T, deriv (φ : ℝ → ℝ) t * m t) +
    (∫ t in Icc 0 T, φ t * g t) + φ 0 * m 0 = 0 at hh
  rw [hleft, hright, hφ0, zero_mul, add_zero] at hh
  linarith

namespace OriginalLSVCoefficientValues

/-- Concrete scalar whole-line construction with a single Borel density,
the common approximating subsequence and the equation at every time.
Every auxiliary premise of the time-integration lemma is discharged from
the original coefficients and the curve already constructed from q_n. -/
theorem scalarCenteredLaw_exists_integrated_density_curve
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
      ∀ t ∈ Icc 0 d.T,
      (∫ x, f x ∂(q t : Measure ℝ)) = (∫ x, f x ∂(μ₀.map Prod.fst : Measure ℝ)) +
        ∫ s in 0..t, (∫ x, d.a (s,x)/2 * (deriv (deriv f) x - deriv f x)
          ∂(q s : Measure ℝ)) := by
  obtain ⟨q, hq, hzero, p, hp, hpos, C, hC, hslice, σ, hσ, hlim, hweak⟩ :=
    d.scalarCenteredLaw_exists_whole_line_density_curve hT lam hlam μ₀ D DD K hK hD hDD hb hsec hc
  refine ⟨q, hq, hzero, p, hp, hpos, C, hC, hslice, σ, hσ, hlim, ?_⟩
  intro f hf hk t ht
  have hbound : ∀ s ∈ Icc 0 d.T, ∀ x, |d.a (s,x)| ≤ d.amax := by
    intro s hs x
    rw [abs_of_pos (d.amin_pos.trans_le (d.a_bounds s hs x).1)]
    exact (d.a_bounds s hs x).2
  have he := scalar_continuous_weak_equation_integrated q hq d.a d.a_measurable d.T d.amax hT
    (d.amin_pos.le.trans d.amin_le_amax) hbound f hf hk (hweak f hf hk) t ht
  rwa [hzero] at he

end OriginalLSVCoefficientValues
end
end LSV
