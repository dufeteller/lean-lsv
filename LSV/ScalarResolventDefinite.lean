import LSV.ScalarResolventGram
import Mathlib.MeasureTheory.Measure.DiracProba

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarResolventFeaturePotential_dirac (x s : ℝ) :
    scalarResolventFeaturePotential (diracProba x) s = scalarResolventFeature x s := by
  change (∫ y, scalarResolventFeature y s ∂Measure.dirac x) = _
  rw [integral_dirac]

/-- The actual resolvent potential is recovered from the one-sided features.
This follows from the proved Gram identity with one law equal to a Dirac mass. -/
theorem scalarResolventPotential_feature (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    Integrable (fun s => scalarResolventFeature x s * scalarResolventFeaturePotential μ s) ∧
      (∫ s, scalarResolventFeature x s * scalarResolventFeaturePotential μ s) =
        scalarResolventPotential μ x := by
  have h := scalarResolventFeaturePotential_gram (diracProba x) μ
  simp_rw [scalarResolventFeaturePotential_dirac] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [scalarResolventPairing_eq_potential]
  change (∫ y, scalarResolventPotential μ y ∂Measure.dirac x) = _
  rw [integral_dirac]

/-- Equality of the L2 features implies equality of the original laws.
Neither law is assumed to have a density or finite moments. -/
theorem scalarResolventFeaturePotential_eq_ae_imp_eq (μ ν : ProbabilityMeasure ℝ)
    (h : scalarResolventFeaturePotential μ =ᵐ[volume] scalarResolventFeaturePotential ν) :
    μ = ν := by
  apply scalarResolventPotential_injective
  funext x
  rw [← (scalarResolventPotential_feature μ x).2,
    ← (scalarResolventPotential_feature ν x).2]
  apply integral_congr_ae
  filter_upwards [h] with s hs
  rw [hs]

/-- The resolvent energy vanishes exactly on equal probability measures.
This closes the separation step of the scalar uniqueness argument; it
does not assume or prove an evolution inequality for that energy. -/
theorem scalarResolventEnergy_eq_zero_iff (μ ν : ProbabilityMeasure ℝ) :
    scalarResolventEnergy μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    exact scalarResolventFeaturePotential_eq_ae_imp_eq μ ν
      (scalarResolventEnergy_zero_feature_eq_ae μ ν h)
  · rintro rfl
    exact scalarResolventEnergy_self μ

theorem scalarResolventEnergy_pos_iff (μ ν : ProbabilityMeasure ℝ) :
    0 < scalarResolventEnergy μ ν ↔ μ ≠ ν := by
  constructor
  · intro h he
    have hz := (scalarResolventEnergy_eq_zero_iff μ ν).mpr he
    linarith
  · intro h
    exact lt_of_le_of_ne (scalarResolventEnergy_nonneg μ ν)
      (Ne.symm (fun he => h ((scalarResolventEnergy_eq_zero_iff μ ν).mp he)))

end
end LSV
