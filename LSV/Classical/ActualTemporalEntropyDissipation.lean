import LSV.ActualTemporalEntropyDissipation
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualRepresentedDualPairing
import LSV.WeightedDualLocalization

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Localization preserves the same already constructed weak fields for ALL
nonnegative temporal tests. No new representative is selected for a weight. -/
theorem weighted_energy_identification (hg : g.SmoothFactorTimeProfile)
    (φ : scalarCompactTests) (hp : ∀ t, 0≤φ t) :
    Integrable (fun w => φ w.1*r.energy w) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∫ w, φ w.1*r.energy w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
        sSup (range ((S.limitDualData hg L).weightedDual φ)) := by
  obtain ⟨C,hC,hb⟩ := temporal_weight_active_bound g.T g.initial.Lx g.initial.Ly φ
  have hfb : ∀ᵐ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly, 0≤φ w.1 ∧ φ w.1≤C :=
    hb.mono (fun w hw => ⟨hp w.1,(le_abs_self _).trans hw⟩)
  have hh := weighted_dual_localization (activeRectMeasure g.T g.initial.Lx g.initial.Ly)
    r.energy r.representedDualDensity (fun w => φ w.1) C r.energy_integrable
    (r.representedDualDensity_integrable hg)
    (φ.property.1.continuous.comp continuous_fst).aestronglyMeasurable hC hfb
    (r.representedDualDensity_le_energy hg) (r.represented_energy_exact hg)
  refine ⟨hh.1,?_⟩
  simpa only [r.represented_weighted_dual_integral hg φ] using hh.2

/-- The actual distributional entropy inequality, with the SAME energy
fields, for every nonnegative smooth compact test inside (0,T). -/
theorem entropy_all_time_tests (hg : g.SmoothFactorTimeProfile)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T) (hp : ∀ t, 0≤φ t) :
    -(∫ t, deriv (φ : ℝ → ℝ) t*S.limitConditionalEntropy L t)+
      ((1-g.rhoStar)/8)*(∫ w, φ w.1*r.energy w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)≤
        ∫ t, φ t*S.limitEntropySource L t := by
  have hh := S.actual_entropy_weighted_variational hg L φ hs hp
  rw [← (r.weighted_energy_identification hg φ hp).2] at hh
  exact hh

def timeEnergy (t : ℝ) : ℝ := ∫ z, r.energy (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly

theorem timeEnergy_integrable : Integrable r.timeEnergy (activeTimeMeasure g.T) :=
  r.energy_integrable.integral_prod_left

/-- Standard temporal form of the same inequality. Fubini is justified by
the established integrability of the ACTUAL weighted energy. -/
theorem entropy_temporal_integral (hg : g.SmoothFactorTimeProfile)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T) (hp : ∀ t, 0≤φ t) :
    -(∫ t, deriv (φ : ℝ → ℝ) t*S.limitConditionalEntropy L t)+
      ((1-g.rhoStar)/8)*(∫ t, φ t*r.timeEnergy t ∂activeTimeMeasure g.T)≤
        ∫ t, φ t*S.limitEntropySource L t := by
  have hh := r.entropy_all_time_tests hg φ hs hp
  have hi := (r.weighted_energy_identification hg φ hp).1
  have he : (∫ w, φ w.1*r.energy w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
      ∫ t, φ t*r.timeEnergy t ∂activeTimeMeasure g.T := by
    unfold activeRectMeasure
    erw [integral_prod _ hi]
    simp only [integral_const_mul,timeEnergy]
  rwa [he] at hh
end ClassicalSelectedFiniteDensitySequence.DissipationRepresentative

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def actualWeakDissipation (L : S.StrongDensityLimit)
    (Dx Dy : ℝ × (ℝ × ℝ) → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.a (w.1,w.2.1)*(Dx w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
    S.limitCenteredPriceDensity L w+(g.timeEta (w.1,w.2.2))^2*(Dy w)^2/L.density w

/-- Main connection theorem: ONE pair of actual weak derivative fields,
constructed from the SAME limit density, works for EVERY temporal entropy
test. No dual limit, energy bound, weighted identity, or new coefficient
hypothesis is an argument of this theorem. This closes the fixed smooth
auxiliary torus entropy passage, not the outer/stochastic book theorem. -/
theorem actual_entropy_dissipation_all_time_tests (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∃ Dx Dy : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly (S.limitCenteredPriceDensity L) Dx (1,0) ∧
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density Dy (0,1) ∧
      (∀ w, S.limitCenteredPriceDensity L w=0 → Dx w=0) ∧
      (∀ w, L.density w=0 → Dy w=0) ∧
      Integrable (S.actualWeakDissipation L Dx Dy) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T → (∀ t, 0≤φ t) →
        Integrable (fun w => φ w.1*S.actualWeakDissipation L Dx Dy w)
          (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
        -(∫ t, deriv (φ : ℝ → ℝ) t*S.limitConditionalEntropy L t)+
          ((1-g.rhoStar)/8)*(∫ w, φ w.1*S.actualWeakDissipation L Dx Dy w
            ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)≤
              ∫ t, φ t*S.limitEntropySource L t := by
  obtain ⟨r⟩ := S.actual_dissipation_representative_exists hg L
  have he : S.actualWeakDissipation L r.Dx r.Dy=r.energy := by
    funext w
    dsimp only [actualWeakDissipation,DissipationRepresentative.energy,DissipationRepresentative.centeredDx]
    rw [S.centered_price_energy_flux_formula L r.Dx]
  refine ⟨r.Dx,r.Dy,r.wx,r.wy,r.zx,r.zy,he.symm ▸ r.energy_integrable,?_⟩
  intro φ hs hp
  rw [he]
  exact ⟨(r.weighted_energy_identification hg φ hp).1,r.entropy_all_time_tests hg φ hs hp⟩
end ClassicalSelectedFiniteDensitySequence
end
end LSV
