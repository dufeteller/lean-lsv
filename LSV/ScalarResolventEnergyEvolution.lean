import LSV.ScalarDensityEnergyChain
import LSV.ScalarResolventDifferenceTime
import LSV.ScalarEnergyInitialTrace
import LSV.ScalarResolventEnergySource

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The full temporal energy identity is derived from the density-tested
PDE. It is not a premise. Local density bounds are needed only at positive
times; the space-time L2 estimate permits the passage to time zero. -/
theorem scalar_resolvent_energy_evolution
    (q ν : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hν : Continuous ν)
    (a p r : ℝ × ℝ → ℝ) (T A : ℝ)
    (ha : Measurable a) (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ z,0≤p z) (hr0 : ∀ z,0≤r z)
    (hb : ∀ t∈Ioc 0 T,∀ x,|a (t,x)|≤A)
    (hps : ∀ t∈Ioc 0 T,Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1)
    (hrs : ∀ t∈Ioc 0 T,Integrable (fun x=>r (t,x)) ∧ (∫ x,r (t,x))=1)
    (hdenp : ∀ t∈Ioc 0 T,volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ))
    (hdenr : ∀ t∈Ioc 0 T,volume.withDensity (fun x=>ENNReal.ofReal (r (t,x)))=(ν t : Measure ℝ))
    (hp2 : MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hr2 : MemLp r 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hbound : ∀ δ t : ℝ,0<δ → δ<t → t≤T → ∃ M : ℝ,0≤M ∧
      (∀ s∈Icc δ t,∀ᵐ x ∂volume,p (s,x)≤M) ∧
      (∀ s∈Icc δ t,∀ᵐ x ∂volume,r (s,x)≤M))
    (heq : HasScalarDensityResolventEvolution q a p T)
    (heν : HasScalarDensityResolventEvolution ν a r T) :
    ∀ t∈Icc 0 T,
      scalarResolventEnergy (q t) (ν t)-scalarResolventEnergy (q 0) (ν 0)=
      ∫ s in 0..t,∫ x,a (s,x)*(p (s,x)-r (s,x))*
        (scalarResolventTransportPotential (q s) x-scalarResolventTransportPotential (ν s) x-(p (s,x)-r (s,x))) := by
  let v := fun z : ℝ × ℝ=>scalarResolventTimeField (fun y=>a (z.1,y)*(p (z.1,y)-r (z.1,y))) z.2
  have hv := scalar_resolvent_difference_time_data q ν a p r T A ha hp hr hp0 hr0 hb hps hrs heq heν
  have hsource := scalarResolvent_density_energy_source_integrable q ν a p r T A ha hp hr hp0 hr0 hb
    (fun s hs=>(hps s hs).1) (fun s hs=>(hrs s hs).1) hdenp hdenr hp2 hr2
  apply scalar_energy_identity_to_initial_time _ _ T
    (scalarResolventEnergy_continuous.comp (hq.prodMk hν)) hsource
  intro δ t hδ hδt htT
  obtain ⟨M,hM,hpb,hrb⟩ := hbound δ t hδ hδt htT
  have hmem (s : ℝ) (hs : s∈Icc δ t) : s∈Ioc 0 T := ⟨hδ.trans_le hs.1,hs.2.trans htT⟩
  have hh := scalar_density_energy_chain_interval q ν hq hν p r v hp hr hp0 hr0 T δ t M (2*A)
    hδ hδt htT hM (fun s hs=>(hps s hs).1) (fun s hs=>(hrs s hs).1) hdenp hdenr hpb hrb hv.1
    (fun s hs=>(hv.2.1 s (hmem s hs)).1) (fun s hs=>(hv.2.1 s (hmem s hs)).2) hv.2.2
  dsimp only [Function.comp_def, Prod.fst, Prod.snd]
  rw [hh,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hδt.le] at hs
  have hsT := hmem s hs
  have hpm : Measurable (fun x=>p (s,x)) := hp.comp (measurable_const.prodMk measurable_id)
  have hrm : Measurable (fun x=>r (s,x)) := hr.comp (measurable_const.prodMk measurable_id)
  have ham : Measurable (fun x=>a (s,x)) := ha.comp (measurable_const.prodMk measurable_id)
  have boundL2 (k : ℝ → ℝ) (hk : Measurable k) (hk0 : ∀ x,0≤k x)
      (hki : Integrable k) (hkb : ∀ᵐ x ∂volume,k x≤M) : MemLp k 2 volume := by
    apply (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).mpr
    have hh : Integrable (fun x=>k x*k x) := hki.mul_bdd hk.aestronglyMeasurable (by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hk0 _)] using hkb)
    simpa only [pow_two] using hh
  have hpt := boundL2 _ hpm (fun x=>hp0 (s,x)) (hps s hsT).1 (hpb s hs)
  have hrt := boundL2 _ hrm (fun x=>hr0 (s,x)) (hrs s hsT).1 (hrb s hs)
  have hfi : Integrable (fun x=>a (s,x)*(p (s,x)-r (s,x))) :=
    ((hps s hsT).1.sub (hrs s hsT).1).bdd_mul ham.aestronglyMeasurable
      (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hb s hsT x))
  have hf2 : MemLp (fun x=>a (s,x)*(p (s,x)-r (s,x))) 2 volume := by
    apply (hpt.sub hrt).of_le_mul (ham.mul (hpm.sub hrm)).aestronglyMeasurable (c:=A)
    apply ae_of_all
    intro x
    change ‖a (s,x)*(p (s,x)-r (s,x))‖≤A*‖p (s,x)-r (s,x)‖
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb s hsT x) (norm_nonneg _)
  exact scalarResolventTimeField_energy_pairing (q s) (ν s) _ _ _ hpm hrm
    (fun x=>hp0 (s,x)) (fun x=>hr0 (s,x)) (hps s hsT).1 (hrs s hsT).1
    hpt hrt hfi hf2 (hdenp s hsT) (hdenr s hsT)

/-- Uniqueness in the class actually provided by the scalar compactness
construction. In contrast to the earlier conditional theorem, no temporal
energy identity or integrability of its source is assumed. -/
theorem scalar_resolvent_density_unique
    (q ν : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hν : Continuous ν)
    (a p r : ℝ × ℝ → ℝ) (T amin amax : ℝ) (hmin : 0≤amin)
    (ha : Measurable a) (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ z,0≤p z) (hr0 : ∀ z,0≤r z)
    (hb : ∀ t∈Icc 0 T,∀ x,amin≤a (t,x) ∧ a (t,x)≤amax)
    (hps : ∀ t∈Ioc 0 T,Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1)
    (hrs : ∀ t∈Ioc 0 T,Integrable (fun x=>r (t,x)) ∧ (∫ x,r (t,x))=1)
    (hdenp : ∀ t∈Ioc 0 T,volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ))
    (hdenr : ∀ t∈Ioc 0 T,volume.withDensity (fun x=>ENNReal.ofReal (r (t,x)))=(ν t : Measure ℝ))
    (hp2 : MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hr2 : MemLp r 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hbound : ∀ δ t : ℝ,0<δ → δ<t → t≤T → ∃ M : ℝ,0≤M ∧
      (∀ s∈Icc δ t,∀ᵐ x ∂volume,p (s,x)≤M) ∧
      (∀ s∈Icc δ t,∀ᵐ x ∂volume,r (s,x)≤M))
    (heq : HasScalarDensityResolventEvolution q a p T)
    (heν : HasScalarDensityResolventEvolution ν a r T)
    (hzero : q 0=ν 0) : ∀ t∈Icc 0 T,q t=ν t := by
  have hab (t : ℝ) (ht : t∈Ioc 0 T) (x : ℝ) : |a (t,x)|≤amax := by
    have hh := hb t ⟨ht.1.le,ht.2⟩ x
    rw [abs_of_nonneg (hmin.trans hh.1)]
    exact hh.2
  have hsource := scalarResolvent_density_energy_source_integrable q ν a p r T amax ha hp hr hp0 hr0 hab
    (fun s hs=>(hps s hs).1) (fun s hs=>(hrs s hs).1) hdenp hdenr hp2 hr2
  have he := scalar_resolvent_energy_evolution q ν hq hν a p r T amax ha hp hr hp0 hr0 hab
    hps hrs hdenp hdenr hp2 hr2 hbound heq heν
  apply scalarResolvent_unique_of_energy_evolution q ν hq hν a (fun z=>p z-r z) ha T amin amax hmin hb
    _ hzero hsource he
  have hw := hp2.sub hr2
  have hsq := (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  filter_upwards [hsq.prod_right_ae] with t ht
  exact (memLp_two_iff_integrable_sq
    ((hp.sub hr).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr ht

end
end LSV
