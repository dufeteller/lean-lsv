import LSV.ScalarResolventEnergyEvolutionL2
import LSV.ScalarResolventDensityTimeAE

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A bounded Borel scalar variance preserves L2 of the occupation
density. The bound is needed only on the time interval of integration. -/
theorem scalar_density_flux_spacetime_L2
    (a p : ℝ × ℝ → ℝ) (T A : ℝ) (ha : Measurable a)
    (hp2 : MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hb : ∀ t∈Ioc 0 T,∀ x,|a (t,x)|≤A) :
    MemLp (fun z=>a z*p z) 2 ((volume.restrict (Ioc 0 T)).prod volume) := by
  apply hp2.of_le_mul (ha.aestronglyMeasurable.mul hp2.aestronglyMeasurable) (c:=A)
  have hm : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume),z.1∈Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hm] with z hz
  change ‖a z*p z‖≤A*‖p z‖
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb z.1 hz z.2) (norm_nonneg _)

/-- Uniqueness follows from the law's tested resolvent equation and actual
L2 occupation densities. All temporal energy identities, time-field
bounds and nonlinear source integrability are derived. Density slices
and their unit masses are used only almost everywhere in time. -/
theorem scalar_resolvent_temporal_tests_unique_L2
    (q ν : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hν : Continuous ν)
    (a p r : ℝ × ℝ → ℝ) (T amin amax : ℝ) (hT : 0≤T) (hmin : 0≤amin)
    (ha : Measurable a) (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ z,0≤p z) (hr0 : ∀ z,0≤r z)
    (hb : ∀ t∈Icc 0 T,∀ x,amin≤a (t,x) ∧ a (t,x)≤amax)
    (hps : ∀ᵐ t ∂volume.restrict (Ioc 0 T),Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1)
    (hrs : ∀ᵐ t ∂volume.restrict (Ioc 0 T),Integrable (fun x=>r (t,x)) ∧ (∫ x,r (t,x))=1)
    (hdenp : ∀ᵐ t ∂volume.restrict (Ioc 0 T),volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ))
    (hdenr : ∀ᵐ t ∂volume.restrict (Ioc 0 T),volume.withDensity (fun x=>ENNReal.ofReal (r (t,x)))=(ν t : Measure ℝ))
    (hp2 : MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hr2 : MemLp r 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (heq : HasScalarResolventTemporalTests q a T)
    (heν : HasScalarResolventTemporalTests ν a T)
    (hzero : q 0=ν 0) : ∀ t∈Icc 0 T,q t=ν t := by
  have hab (t : ℝ) (ht : t∈Ioc 0 T) (x : ℝ) : |a (t,x)|≤amax := by
    have hh := hb t ⟨ht.1.le,ht.2⟩ x
    rw [abs_of_nonneg (hmin.trans hh.1)]
    exact hh.2
  have hpf := scalar_density_flux_spacetime_L1_ae a p T amax ha hp hp0 hab hps
  have hrf := scalar_density_flux_spacetime_L1_ae a r T amax ha hr hr0 hab hrs
  have hpf2 := scalar_density_flux_spacetime_L2 a p T amax ha hp2 hab
  have hrf2 := scalar_density_flux_spacetime_L2 a r T amax ha hr2 hab
  have hpe := scalar_density_resolvent_evolution_ae q a p T hT ha hp hp0 hdenp
    hpf.prod_right_ae hpf2 heq
  have hre := scalar_density_resolvent_evolution_ae ν a r T hT ha hr hr0 hdenr
    hrf.prod_right_ae hrf2 heν
  exact scalar_resolvent_density_unique_L2 q ν hq hν a p r T amin amax hmin ha hp hr hp0 hr0
    hb hps hrs hdenp hdenr hp2 hr2 hpe hre hzero

end
end LSV
