import LSV.ScalarDensityEnergyChainL2
import LSV.ScalarResolventPrimitiveAE
import LSV.ScalarResolventDifferenceTime
import LSV.ScalarResolventEnergySource
import LSV.ScalarEnergyBoundaryTrace

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The actual energy source and energy evolution follow from the tested
resolvent PDE with space-time L2 densities. Density representations and
unit masses are required only almost everywhere in time. No local L∞
bound, initial density, or initial position moment is assumed. -/
theorem scalar_resolvent_energy_evolution_L2
    (q ν : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hν : Continuous ν)
    (a p r : ℝ × ℝ → ℝ) (T A : ℝ)
    (ha : Measurable a) (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ z,0≤p z) (hr0 : ∀ z,0≤r z)
    (hb : ∀ t∈Ioc 0 T,∀ x,|a (t,x)|≤A)
    (hps : ∀ᵐ t ∂volume.restrict (Ioc 0 T),Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1)
    (hrs : ∀ᵐ t ∂volume.restrict (Ioc 0 T),Integrable (fun x=>r (t,x)) ∧ (∫ x,r (t,x))=1)
    (hdenp : ∀ᵐ t ∂volume.restrict (Ioc 0 T),volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ))
    (hdenr : ∀ᵐ t ∂volume.restrict (Ioc 0 T),volume.withDensity (fun x=>ENNReal.ofReal (r (t,x)))=(ν t : Measure ℝ))
    (hp2 : MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hr2 : MemLp r 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (heq : HasScalarDensityResolventEvolution q a p T)
    (heν : HasScalarDensityResolventEvolution ν a r T) :
    let G := fun s => ∫ x,a (s,x)*(p (s,x)-r (s,x))*
        (scalarResolventTransportPotential (q s) x-scalarResolventTransportPotential (ν s) x-(p (s,x)-r (s,x)))
    IntegrableOn G (Icc 0 T) ∧
    ∀ t∈Icc 0 T,
      scalarResolventEnergy (q t) (ν t)-scalarResolventEnergy (q 0) (ν 0)=∫ s in 0..t,G s := by
  let Vp := fun z : ℝ × ℝ => scalarResolventTimeField (fun y=>a (z.1,y)*p (z.1,y)) z.2
  let Vr := fun z : ℝ × ℝ => scalarResolventTimeField (fun y=>a (z.1,y)*r (z.1,y)) z.2
  let v := fun z => Vp z-Vr z
  let w := fun z => p z-r z
  let E := fun s => scalarResolventEnergy (q s) (ν s)
  let F := fun s => 2*∫ x,v (s,x)*w (s,x)
  let G := fun s => ∫ x,a (s,x)*(p (s,x)-r (s,x))*
        (scalarResolventTransportPotential (q s) x-scalarResolventTransportPotential (ν s) x-(p (s,x)-r (s,x)))
  have hv : MemLp v 2 ((volume.restrict (Ioc 0 T)).prod volume) := heq.1.sub heν.1
  have hw : MemLp w 2 ((volume.restrict (Ioc 0 T)).prod volume) := hp2.sub hr2
  have hvm : Measurable v :=
    (scalarResolventTimeField_joint_measurable _ (ha.mul hp)).sub
      (scalarResolventTimeField_joint_measurable _ (ha.mul hr))
  have hpD := scalar_resolvent_time_primitive_ae q a p T A ha hp hp0 hb hps heq
  have hrD := scalar_resolvent_time_primitive_ae ν a r T A ha hr hr0 hb hrs heν
  have hprimitive := scalar_time_primitive_sub
    (fun z=>scalarResolventPotential (q z.1) z.2) (fun z=>scalarResolventPotential (ν z.1) z.2)
    Vp Vr T hpD.1 hrD.1 hpD.2 hrD.2
  have hF : IntegrableOn F (Ioc 0 T) :=
    (hv.integrable_mul hw).integral_prod_left.const_mul 2
  have hFG : F =ᵐ[volume.restrict (Ioc 0 T)] G := by
    filter_upwards [hps,hrs,hdenp,hdenr,hp2.integrable_sq.prod_right_ae,
      hr2.integrable_sq.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with s hps hrs hdp hdr hpt hrt hs
    have hpm : Measurable (fun x=>p (s,x)) := hp.comp (measurable_const.prodMk measurable_id)
    have hrm : Measurable (fun x=>r (s,x)) := hr.comp (measurable_const.prodMk measurable_id)
    have ham : Measurable (fun x=>a (s,x)) := ha.comp (measurable_const.prodMk measurable_id)
    have hpt : MemLp (fun x=>p (s,x)) 2 volume :=
      (memLp_two_iff_integrable_sq hpm.aestronglyMeasurable).mpr hpt
    have hrt : MemLp (fun x=>r (s,x)) 2 volume :=
      (memLp_two_iff_integrable_sq hrm.aestronglyMeasurable).mpr hrt
    have hfi : Integrable (fun x=>a (s,x)*(p (s,x)-r (s,x))) :=
      (hps.1.sub hrs.1).bdd_mul ham.aestronglyMeasurable
        (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hb s hs x))
    have hf2 : MemLp (fun x=>a (s,x)*(p (s,x)-r (s,x))) 2 volume := by
      apply (hpt.sub hrt).of_le_mul (ham.mul (hpm.sub hrm)).aestronglyMeasurable (c:=A)
      apply ae_of_all
      intro x
      change ‖a (s,x)*(p (s,x)-r (s,x))‖≤A*‖p (s,x)-r (s,x)‖
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb s hs x) (norm_nonneg _)
    have hvi (x : ℝ) : v (s,x)=scalarResolventTimeField (fun y=>a (s,y)*(p (s,y)-r (s,y))) x := by
      dsimp only [v,Vp,Vr]
      simp_rw [mul_sub]
      symm
      apply scalarResolventTimeField_sub
      · exact hps.1.bdd_mul ham.aestronglyMeasurable
          (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using hb s hs y))
      · exact hrs.1.bdd_mul ham.aestronglyMeasurable
          (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using hb s hs y))
    change 2*(∫ x,v (s,x)*(p (s,x)-r (s,x)))=G s
    simp_rw [hvi]
    exact scalarResolventTimeField_energy_pairing (q s) (ν s) _ _ _ hpm hrm
      (fun x=>hp0 (s,x)) (fun x=>hr0 (s,x)) hps.1 hrs.1 hpt hrt hfi hf2 hdp hdr
  have hG : IntegrableOn G (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hF.congr hFG
  have hE : Continuous E := scalarResolventEnergy_continuous.comp (hq.prodMk hν)
  have hinterior (c d : ℝ) (hc : 0<c) (hcd : c<d) (hdT : d<T) : E d-E c=∫ s in c..d,G s := by
    have hh := scalar_density_energy_chain_L2_interior q ν hq hν p r v hp hr hvm hp0 hr0 T
      (hps.mono (fun _ h=>h.1)) (hrs.mono (fun _ h=>h.1)) hdenp hdenr hp2 hr2 hv hprimitive c d hc hcd hdT
    change E d-E c=_ at hh
    rw [hh,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    have hfg := (ae_restrict_iff' measurableSet_Ioc).mp hFG
    filter_upwards [hfg] with s hs hsd
    rw [uIoc_of_le hcd.le] at hsd
    exact hs ⟨hc.trans hsd.1,hsd.2.trans hdT.le⟩
  change IntegrableOn G (Icc 0 T) ∧ _
  refine ⟨hG,?_⟩
  exact scalar_energy_identity_to_both_endpoints E G T hE hG hinterior

/-- Scalar uniqueness from the density-tested evolution with L2 occupation
densities. Neither bounded densities nor densities at every positive time
are premises. The initial law may be any probability measure. -/
theorem scalar_resolvent_density_unique_L2
    (q ν : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hν : Continuous ν)
    (a p r : ℝ × ℝ → ℝ) (T amin amax : ℝ) (hmin : 0≤amin)
    (ha : Measurable a) (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ z,0≤p z) (hr0 : ∀ z,0≤r z)
    (hb : ∀ t∈Icc 0 T,∀ x,amin≤a (t,x) ∧ a (t,x)≤amax)
    (hps : ∀ᵐ t ∂volume.restrict (Ioc 0 T),Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1)
    (hrs : ∀ᵐ t ∂volume.restrict (Ioc 0 T),Integrable (fun x=>r (t,x)) ∧ (∫ x,r (t,x))=1)
    (hdenp : ∀ᵐ t ∂volume.restrict (Ioc 0 T),volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ))
    (hdenr : ∀ᵐ t ∂volume.restrict (Ioc 0 T),volume.withDensity (fun x=>ENNReal.ofReal (r (t,x)))=(ν t : Measure ℝ))
    (hp2 : MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hr2 : MemLp r 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (heq : HasScalarDensityResolventEvolution q a p T)
    (heν : HasScalarDensityResolventEvolution ν a r T)
    (hzero : q 0=ν 0) : ∀ t∈Icc 0 T,q t=ν t := by
  have hab (t : ℝ) (ht : t∈Ioc 0 T) (x : ℝ) : |a (t,x)|≤amax := by
    have hh := hb t ⟨ht.1.le,ht.2⟩ x
    rw [abs_of_nonneg (hmin.trans hh.1)]
    exact hh.2
  have he := scalar_resolvent_energy_evolution_L2 q ν hq hν a p r T amax ha hp hr hp0 hr0 hab
    hps hrs hdenp hdenr hp2 hr2 heq heν
  apply scalarResolvent_unique_of_energy_evolution q ν hq hν a (fun z=>p z-r z) ha T amin amax hmin hb
    _ hzero he.1 he.2
  have hw := hp2.sub hr2
  have hsq := (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  filter_upwards [hsq.prod_right_ae] with t ht
  exact (memLp_two_iff_integrable_sq
    ((hp.sub hr).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr ht

end
end LSV
