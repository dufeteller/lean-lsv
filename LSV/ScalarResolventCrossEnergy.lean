import LSV.ScalarBoundedDensityPairing
import LSV.ScalarResolventDensityEnergy

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Symmetric pairing of two signed differences of probability laws. -/
def scalarResolventCrossEnergy (μ ν κ ξ : ProbabilityMeasure ℝ) : ℝ :=
  scalarResolventPairing κ μ + scalarResolventPairing ξ ν -
    scalarResolventPairing κ ν - scalarResolventPairing ξ μ

theorem scalarResolventCrossEnergy_symm (μ ν κ ξ : ProbabilityMeasure ℝ) :
    scalarResolventCrossEnergy μ ν κ ξ=scalarResolventCrossEnergy κ ξ μ ν := by
  unfold scalarResolventCrossEnergy
  rw [scalarResolventPairing_symm κ μ,scalarResolventPairing_symm ξ ν,
    scalarResolventPairing_symm κ ν,scalarResolventPairing_symm ξ μ]
  ring

theorem scalarResolventCrossEnergy_self (μ ν : ProbabilityMeasure ℝ) :
    scalarResolventCrossEnergy μ ν μ ν=scalarResolventEnergy μ ν := rfl

/-- The second law difference is represented by its actual densities;
the first may still be singular. -/
theorem scalarResolventCrossEnergy_eq_density
    (μ ν κ ξ : ProbabilityMeasure ℝ) (p r : ℝ → ℝ)
    (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ x,0≤p x) (hr0 : ∀ x,0≤r x)
    (hpi : Integrable p) (hri : Integrable r)
    (hκ : volume.withDensity (fun x=>ENNReal.ofReal (p x))=(κ : Measure ℝ))
    (hξ : volume.withDensity (fun x=>ENNReal.ofReal (r x))=(ξ : Measure ℝ)) :
    scalarResolventCrossEnergy μ ν κ ξ=
      ∫ x,(scalarResolventPotential μ x-scalarResolventPotential ν x)*(p x-r x) := by
  let u := fun x=>scalarResolventPotential μ x-scalarResolventPotential ν x
  have hu : Continuous u := (scalarResolventPotential_continuous μ).sub (scalarResolventPotential_continuous ν)
  have hb (x : ℝ) : ‖u x‖≤1 := by
    change |scalarResolventPotential μ x-scalarResolventPotential ν x|≤1
    rw [abs_le]
    have h1 := scalarResolventPotential_bounds μ x
    have h2 := scalarResolventPotential_bounds ν x
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  have hpu := hpi.mul_bdd hu.aestronglyMeasurable (ae_of_all _ hb)
  have hru := hri.mul_bdd hu.aestronglyMeasurable (ae_of_all _ hb)
  have he : scalarResolventCrossEnergy μ ν κ ξ=(∫ x,u x ∂(κ : Measure ℝ))-(∫ x,u x ∂(ξ : Measure ℝ)) := by
    unfold scalarResolventCrossEnergy
    simp only [scalarResolventPairing_eq_potential,u]
    have hi (α β : ProbabilityMeasure ℝ) : Integrable (scalarResolventPotential α) (β : Measure ℝ) :=
      (scalarResolventPotentialBCF α).integrable _
    rw [integral_sub (hi μ κ) (hi ν κ), integral_sub (hi μ ξ) (hi ν ξ)]
    ring
  rw [he,← hκ,← hξ,integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hp0),
    integral_withDensity_ofReal _ _ hr.aemeasurable (ae_of_all _ hr0)]
  change (∫ x,p x*u x)-(∫ x,r x*u x)=∫ x,u x*(p x-r x)
  rw [← integral_sub hpu hru]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by ring)

end
end LSV
