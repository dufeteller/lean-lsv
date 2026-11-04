import LSV.ScalarResolventEnergyEstimate
import LSV.ScalarWeakBridge

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarResolventPotential_hasWeakDerivative (μ : ProbabilityMeasure ℝ) :
    HasWeakScalarDerivative (scalarResolventPotential μ) (scalarResolventPotentialGradient μ) := by
  have hu := (scalarResolventPotential_integrable_mass μ).1
  have hG := (scalarResolventFeaturePotential_integrable_mass μ).1
  refine ⟨hu.locallyIntegrable, (hG.sub hu).locallyIntegrable, ?_⟩
  intro φ
  have he := scalarResolventPotential_weak_derivative μ φ.1 φ.2.1 φ.2.2
  linarith

/-- Products with scalar compact smooth tests are integrable even if the
density is unbounded. -/
theorem scalar_integrable_compact_product (p φ : ℝ → ℝ) (hi : Integrable p)
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    Integrable (fun x => p x*φ x) := by
  obtain ⟨C,hC⟩ := hφ.bounded_above_of_compact_support hk
  exact hi.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hC)

/-- Identifies the first-order feature derivative with the SAME density
that represents the given law. The measure-density identity is explicit. -/
theorem scalarResolventFeaturePotential_hasWeakDerivative
    (μ : ProbabilityMeasure ℝ) (p : ℝ → ℝ) (hp : Measurable p)
    (hpos : ∀ x, 0 ≤ p x) (hi : Integrable p)
    (hμ : volume.withDensity (fun x => ENNReal.ofReal (p x)) = (μ : Measure ℝ)) :
    HasWeakScalarDerivative (scalarResolventFeaturePotential μ)
      (fun x => scalarResolventFeaturePotential μ x-p x) := by
  have hG := (scalarResolventFeaturePotential_integrable_mass μ).1
  refine ⟨hG.locallyIntegrable, (hG.sub hi).locallyIntegrable, ?_⟩
  intro φ
  have hd : ContDiff ℝ ∞ (deriv (φ : ℝ → ℝ)) := φ.2.1.deriv'
  have hGφ := scalar_integrable_compact_product _ _ hG φ.2.1.continuous φ.2.2
  have hGdφ := scalar_integrable_compact_product _ _ hG hd.continuous φ.2.2.deriv
  have hpφ := scalar_integrable_compact_product _ _ hi φ.2.1.continuous φ.2.2
  have he := scalarResolventFeaturePotential_green μ φ.1 φ.2.1 φ.2.2
  rw [← hμ, integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hpos)] at he
  simp only [mul_add] at he
  rw [integral_add hGφ hGdφ] at he
  simp only [sub_mul]
  rw [integral_sub hGφ hpφ]
  linarith

/-- The potential has second weak derivative u-p. This is derived from
the first derivative and the Green identity, not postulated as an elliptic
regularity theorem or a regularity assumption on the density. -/
theorem scalarResolventPotentialGradient_hasWeakDerivative
    (μ : ProbabilityMeasure ℝ) (p : ℝ → ℝ) (hp : Measurable p)
    (hpos : ∀ x, 0 ≤ p x) (hi : Integrable p)
    (hμ : volume.withDensity (fun x => ENNReal.ofReal (p x)) = (μ : Measure ℝ)) :
    HasWeakScalarDerivative (scalarResolventPotentialGradient μ)
      (fun x => scalarResolventPotential μ x-p x) := by
  have hu := (scalarResolventPotential_integrable_mass μ).1
  have hG := (scalarResolventFeaturePotential_integrable_mass μ).1
  refine ⟨(hG.sub hu).locallyIntegrable, (hu.sub hi).locallyIntegrable, ?_⟩
  intro φ
  have hd : ContDiff ℝ ∞ (deriv (φ : ℝ → ℝ)) := φ.2.1.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv (φ : ℝ → ℝ))) := hd.deriv'
  have huφ := scalar_integrable_compact_product _ _ hu φ.2.1.continuous φ.2.2
  have huddφ := scalar_integrable_compact_product _ _ hu hdd.continuous φ.2.2.deriv.deriv
  have hpφ := scalar_integrable_compact_product _ _ hi φ.2.1.continuous φ.2.2
  have he := scalarResolventPotential_green μ φ.1 φ.2.1 φ.2.2
  rw [← hμ, integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hpos)] at he
  simp only [mul_sub] at he
  rw [integral_sub huφ huddφ] at he
  have hw := scalarResolventPotential_weak_derivative μ (deriv (φ : ℝ → ℝ)) hd φ.2.2.deriv
  simp only [sub_mul]
  rw [integral_sub huφ hpφ]
  linarith

/-- An L2 density yields genuine first and second weak derivatives of its
resolvent, all in L2. The fields are explicit functions of μ and p. -/
theorem scalarResolventDensity_H2
    (μ : ProbabilityMeasure ℝ) (p : ℝ → ℝ) (hp : Measurable p)
    (hpos : ∀ x, 0 ≤ p x) (hi : Integrable p) (hp2 : MemLp p 2 volume)
    (hμ : volume.withDensity (fun x => ENNReal.ofReal (p x)) = (μ : Measure ℝ)) :
    HasWeakScalarDerivative (scalarResolventPotential μ) (scalarResolventPotentialGradient μ) ∧
    HasWeakScalarDerivative (scalarResolventPotentialGradient μ)
      (fun x => scalarResolventPotential μ x-p x) ∧
    MemLp (scalarResolventPotential μ) 2 volume ∧
    MemLp (scalarResolventPotentialGradient μ) 2 volume ∧
    MemLp (fun x => scalarResolventPotential μ x-p x) 2 volume :=
  ⟨scalarResolventPotential_hasWeakDerivative μ,
    scalarResolventPotentialGradient_hasWeakDerivative μ p hp hpos hi hμ,
    scalarResolventPotential_memLp_two μ, scalarResolventPotentialGradient_memLp_two μ,
    (scalarResolventPotential_memLp_two μ).sub hp2⟩

end
end LSV
