import LSV.ScalarResolventDensityTime
import LSV.ScalarResolventEnergyPairing

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Actual densities and their proved space-time L2 bounds make the full
energy source integrable up to zero. No density of the initial law is
required, and integrability of the energy source is not a premise. -/
theorem scalarResolvent_density_energy_source_integrable
    (μ ν : ℝ → ProbabilityMeasure ℝ) (a p r : ℝ × ℝ → ℝ)
    (T A : ℝ) (ha : Measurable a) (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ z, 0 ≤ p z) (hr0 : ∀ z, 0 ≤ r z)
    (hab : ∀ t ∈ Ioc 0 T, ∀ x, |a (t,x)| ≤ A)
    (hpi : ∀ t ∈ Ioc 0 T, Integrable (fun x => p (t,x)))
    (hri : ∀ t ∈ Ioc 0 T, Integrable (fun x => r (t,x)))
    (hμ : ∀ t ∈ Ioc 0 T,
      volume.withDensity (fun x => ENNReal.ofReal (p (t,x))) = (μ t : Measure ℝ))
    (hν : ∀ t ∈ Ioc 0 T,
      volume.withDensity (fun x => ENNReal.ofReal (r (t,x))) = (ν t : Measure ℝ))
    (hp2 : MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hr2 : MemLp r 2 ((volume.restrict (Ioc 0 T)).prod volume)) :
    IntegrableOn (fun t => ∫ x, a (t,x)*(p (t,x)-r (t,x))*
      (scalarResolventTransportPotential (μ t) x-
        scalarResolventTransportPotential (ν t) x-(p (t,x)-r (t,x)))) (Icc 0 T) := by
  let τ := volume.restrict (Ioc 0 T)
  let w := fun z : ℝ × ℝ => p z-r z
  let f := fun z : ℝ × ℝ => a z*w z
  have hw2 : MemLp w 2 (τ.prod volume) := hp2.sub hr2
  have hf2 : MemLp f 2 (τ.prod volume) := by
    apply hw2.of_le_mul (ha.aestronglyMeasurable.mul hw2.aestronglyMeasurable) (c := A)
    have hm : ∀ᵐ z : ℝ × ℝ ∂τ.prod volume, z.1 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hm] with z hz
    change ‖a z*w z‖ ≤ A*‖w z‖
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hab z.1 hz z.2) (norm_nonneg _)
  have hfi (t : ℝ) (ht : t ∈ Ioc 0 T) : Integrable (fun x => f (t,x)) := by
    change Integrable (fun x => a (t,x)*(p (t,x)-r (t,x)))
    have hat : AEStronglyMeasurable (fun x => a (t,x)) volume :=
      (ha.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    simpa only [mul_comm,Pi.sub_apply] using ((hpi t ht).sub (hri t ht)).mul_bdd hat
      (ae_of_all _ (fun x => by
        change ‖a (t,x)‖ ≤ A
        simpa only [Real.norm_eq_abs] using hab t ht x))
  have hv2 := scalarResolventTimeField_spacetime_memLp_two f τ (ha.mul (hp.sub hr))
    ((ae_restrict_mem measurableSet_Ioc).mono hfi) hf2
  have hsource : Integrable (fun t => 2*(∫ x,
      scalarResolventTimeField (fun y => f (t,y)) x*w (t,x))) τ :=
    (hv2.integrable_mul hw2).integral_prod_left.const_mul 2
  have hps := (memLp_two_iff_integrable_sq hp2.aestronglyMeasurable).mp hp2
  have hrs := (memLp_two_iff_integrable_sq hr2.aestronglyMeasurable).mp hr2
  have hfs := (memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  apply hsource.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hps.prod_right_ae,
    hrs.prod_right_ae,hfs.prod_right_ae] with t ht hpt hrt hft
  exact scalarResolventTimeField_energy_pairing (μ t) (ν t)
    (fun x => p (t,x)) (fun x => r (t,x)) (fun x => f (t,x))
    (hp.comp (measurable_const.prodMk measurable_id))
    (hr.comp (measurable_const.prodMk measurable_id))
    (fun x => hp0 (t,x)) (fun x => hr0 (t,x)) (hpi t ht) (hri t ht)
    ((memLp_two_iff_integrable_sq
      (hp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hpt)
    ((memLp_two_iff_integrable_sq
      (hr.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hrt)
    (hfi t ht)
    ((memLp_two_iff_integrable_sq
      ((ha.mul (hp.sub hr)).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hft)
    (hμ t ht) (hν t ht)

end
end LSV
