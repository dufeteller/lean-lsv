import LSV.Classical.ActualWeakPriceCentering
import LSV.Classical.ActualTimewiseConditionalBudgets
import LSV.ConditionalCenteredRootEstimate

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def rawCenteredPriceScore (L : S.StrongDensityLimit) (D : ℝ × (ℝ × ℝ) → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  D w/L.density w-S.rawPriceDerivativeMean L D (w.1,w.2.1)

def actualPriceWeight (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.timeV w/g.limitConditionalMoment L.density (w.1,w.2.1)

theorem limitCenteredPriceDensity_eq_density_weight (L : S.StrongDensityLimit)
    (w : ℝ × (ℝ × ℝ)) :
    S.limitCenteredPriceDensity L w=L.density w*S.actualPriceWeight L w := by
  change g.timeV w*L.density w/g.limitConditionalMoment L.density (w.1,w.2.1)=_
  dsimp [actualPriceWeight]; ring

theorem actualPriceWeight_positive (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∀ᵐ t ∂activeTimeMeasure g.T,∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,
      0<S.actualPriceWeight L (t,z) := by
  have hM := S.limit_conditional_moment_positive hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  filter_upwards [Measure.ae_ae_of_ae_prod hM] with t ht
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz
  exact div_pos ((g.coeff t).pV z) hz

theorem actualPriceWeight_inverse_power_integrable (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (β : ℝ) (hβ : 1≤β) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      Integrable (fun z => L.density (t,z)*(S.actualPriceWeight L (t,z))^(-β))
        (rectangleMeasure g.initial.Lx g.initial.Ly) := by
  have hh := S.actual_timewise_conditional_budgets hg L β 2 2 hβ
    (by norm_num [Real.holderConjugate_iff])
  filter_upwards [hh] with t ht
  have hi := ht.2.1
  change Integrable (fun z => ((S.actualPriceWeight L (t,z))⁻¹)^β*L.density (t,z))
    (rectangleMeasure g.initial.Lx g.initial.Ly) at hi
  simpa only [Real.rpow_neg_eq_inv_rpow,mul_comm] using hi

namespace DissipationRepresentative
variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Actual price energy expressed through the centered raw score, for the
same variational derivative and the same conditional flux. -/
theorem actual_centered_price_energy_identity (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hz : ∀ w,L.density w=0 → D w=0) :
    ∀ᵐ t ∂activeTimeMeasure g.T,∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,
      (r.centeredDx (t,z))^2/S.limitCenteredPriceInverseDensity L (t,z)=
        g.a (t,z.1)*L.density (t,z)*S.actualPriceWeight L (t,z)*
          (S.rawCenteredPriceScore L D (t,z))^2 := by
  filter_upwards [r.actual_price_centered_score_identity D hw hz] with t ht
  filter_upwards [ht] with z hz
  change (r.centeredDx (t,z))^2/(S.limitCenteredPriceDensity L (t,z)/g.a (t,z.1))=_
  rw [hz,centered_flux_energy_identity,S.limitCenteredPriceDensity_eq_density_weight L]
  dsimp [rawCenteredPriceScore]
  ring

/-- The true centered score energy is bounded by total dissipation divided
by the original scalar ellipticity constant. No minimum of V occurs. -/
theorem actual_centered_price_score_energy (hg : g.SmoothFactorTimeProfile)
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hz : ∀ w,L.density w=0 → D w=0)
    (amin : ℝ) (hmin : 0<amin)
    (ha : ∀ t∈Icc 0 g.T,∀ x,amin≤g.a (t,x)) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      Integrable (fun z => L.density (t,z)*S.actualPriceWeight L (t,z)*
        (S.rawCenteredPriceScore L D (t,z))^2) (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
      (∫ z,L.density (t,z)*S.actualPriceWeight L (t,z)*
        (S.rawCenteredPriceScore L D (t,z))^2 ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤r.timeEnergy t/amin := by
  have hp := (S.actual_density_active_rect_L1 L).2.1
  filter_upwards [r.actual_centered_price_energy_identity D hw hz,r.ix.prod_right_ae,
    r.energy_integrable.prod_right_ae,Measure.ae_ae_of_ae_prod hp,
    S.actualPriceWeight_positive hg L,ae_restrict_mem measurableSet_Ioc]
    with t he hi htot hp hW ht
  have hainv : Continuous (fun z : ℝ × ℝ => (g.a (t,z.1))⁻¹) :=
    (g.smooth_a.continuous.comp (continuous_const.prodMk continuous_fst)).inv₀
      (fun z => (g.positive_a t z.1).ne')
  have hb : ∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,‖(g.a (t,z.1))⁻¹‖≤1/amin := by
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (g.positive_a t z.1)),← one_div]
    exact one_div_le_one_div_of_le hmin (ha t ⟨ht.1.le,ht.2⟩ z.1)
  have hiE : Integrable (fun z => L.density (t,z)*S.actualPriceWeight L (t,z)*
      (S.rawCenteredPriceScore L D (t,z))^2) (rectangleMeasure g.initial.Lx g.initial.Ly) := by
    apply (hi.bdd_mul hainv.aestronglyMeasurable hb).congr
    filter_upwards [he] with z hz
    change (g.a (t,z.1))⁻¹*((r.centeredDx (t,z))^2/S.limitCenteredPriceInverseDensity L (t,z))=_
    rw [hz]
    field_simp [ne_of_gt (g.positive_a t z.1)]
  refine ⟨hiE,?_⟩
  have hh := integral_mono_ae hiE (htot.div_const amin) (by
    filter_upwards [he,hp,hW] with z he hp hW
    have hz0 : 0≤L.density (t,z)*S.actualPriceWeight L (t,z)*(S.rawCenteredPriceScore L D (t,z))^2 := by positivity
    have hy0 : 0≤(g.timeEta (t,z.2))^2*(r.Dy (t,z))^2/L.density (t,z) := by positivity
    change _≤r.energy (t,z)/amin
    apply (le_div_iff₀ hmin).mpr
    change _≤(r.centeredDx (t,z))^2/S.limitCenteredPriceInverseDensity L (t,z)+_
    rw [he]
    have hh := mul_le_mul_of_nonneg_right (ha t ⟨ht.1.le,ht.2⟩ z.1) hz0
    nlinarith [hh])
  simpa only [integral_div,timeEnergy] using hh

end DissipationRepresentative
end ClassicalSelectedFiniteDensitySequence
end
end LSV
