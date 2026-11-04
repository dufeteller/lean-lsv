import LSV.AllTimeScalarMoments
import LSV.Classical.TorusInitialLaw

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Scalar target moments are continuous by genuine compact parametric
integration; no regularity of the joint density at each time is assumed. -/
theorem prescribed_scalar_moment_continuous (χ : ℝ → ℝ) (hχ : Continuous χ) :
    Continuous (fun t => ∫ x in Icc 0 g.initial.Lx, χ x*g.q (t,x)) := by
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact (hχ.comp continuous_snd).mul g.continuous_q

/-- The occupation marginal already identified in space-time supplies the
scalar moment identity almost everywhere in time. -/
theorem densityMoment_scalar_ae (L : S.StrongDensityLimit) (χ : ℝ → ℝ) (hχ : Continuous χ) :
    S.densityMoment L (fun z => χ z.1) =ᵐ[compactTimeMeasure g.T]
      (fun t => ∫ x in Icc 0 g.initial.Lx, χ x*g.q (t,x)) := by
  have hm := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have hm' : ∀ᵐ t ∂activeTimeMeasure g.T, ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),
      (∫ y in Icc 0 g.initial.Ly, L.density (t,(x,y)))=g.q (t,x) := Measure.ae_ae_of_ae_prod hm
  have hmeasure : activeTimeMeasure g.T=compactTimeMeasure g.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
  rw [hmeasure] at hm'
  obtain ⟨hi,_,_⟩ := continuous_cylinder_products_L1 g.T g.initial.Lx g.initial.Ly
    (fun w => χ w.2.1) (hχ.comp (continuous_fst.comp continuous_snd))
    (fun n => S.density (L.index n)) L.density (fun n => S.density_integrable (L.index n))
    (L1.integrable_coeFn L.density)
    (fun n => ae_of_all _ (fun w => S.density_outside_time (L.index n) w)) L.support
    (S.density_limit_L1_integral L.index L.density L.strong)
  have hi' := hi.prod_right_ae.filter_mono (ae_mono (show compactTimeMeasure g.T ≤ (volume : Measure ℝ) from Measure.restrict_le_self))
  filter_upwards [hm',hi'] with t ht hit
  change (∫ z, χ z.1*L.density (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly)=_
  change (∫ z, χ z.1*L.density (t,z) ∂(volume.restrict (Icc 0 g.initial.Lx)).prod (volume.restrict (Icc 0 g.initial.Ly)))=_
  rw [integral_prod _ hit]
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  rw [integral_const_mul,hx]

/-- Calibration at EVERY time follows from continuity of both moment
representatives, not from treating an occupation-a.e. identity as pointwise. -/
theorem continuousMoment_scalar_all_time (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (hpχ : Function.Periodic χ g.initial.Lx)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    S.continuousMoment hg L (fun z => χ z.1) (hχ.comp continuous_fst)
      ⟨fun _ => hpχ,fun _ _ => rfl⟩ t = (∫ x in Icc 0 g.initial.Lx, χ x*g.q (t,x)) := by
  have hs := S.continuousMoment_spec hg L (fun z => χ z.1) (hχ.comp continuous_fst)
    ⟨fun _ => hpχ,fun _ _ => rfl⟩
  have hae := hs.2.2.1.trans (S.densityMoment_scalar_ae L χ hχ)
  exact Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt g.positive_T) hae hs.1
    (prescribed_scalar_moment_continuous (g := g) χ hχ).continuousOn ht
end ClassicalSelectedFiniteDensitySequence
end
end LSV
