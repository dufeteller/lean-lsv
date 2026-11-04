import LSV.ScalarL2PrimitivePairing
import LSV.L2EnergyDifferenceChain

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Energy chain for actual resolvent potentials with only space-time L2
densities and time field. The density representation and spatial L1
integrability are needed only for almost every positive time. -/
theorem scalar_density_energy_chain_L2_interior
    (q ν : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hν : Continuous ν)
    (p r v : ℝ × ℝ → ℝ) (hp : Measurable p) (hr : Measurable r) (hvm : Measurable v)
    (hp0 : ∀ z,0≤p z) (hr0 : ∀ z,0≤r z) (T : ℝ)
    (hpi : ∀ᵐ s ∂volume.restrict (Ioc 0 T),Integrable (fun x => p (s,x)))
    (hri : ∀ᵐ s ∂volume.restrict (Ioc 0 T),Integrable (fun x => r (s,x)))
    (hdenp : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      volume.withDensity (fun x => ENNReal.ofReal (p (s,x)))=(q s : Measure ℝ))
    (hdenr : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      volume.withDensity (fun x => ENNReal.ofReal (r (s,x)))=(ν s : Measure ℝ))
    (hp2 : MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hr2 : MemLp r 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hv : MemLp v 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hprimitive : ∀ s∈Icc 0 T,
      (fun x => scalarResolventPotential (q s) x-scalarResolventPotential (ν s) x) =ᵐ[volume]
      (fun x => scalarResolventPotential (q 0) x-scalarResolventPotential (ν 0) x+
        ∫ z in 0..s,v (z,x)))
    (a b : ℝ) (ha : 0<a) (hab : a<b) (hbT : b<T) :
    scalarResolventEnergy (q b) (ν b)-scalarResolventEnergy (q a) (ν a)=
      2*∫ s in a..b,∫ x,v (s,x)*(p (s,x)-r (s,x)) := by
  let S : Set (ℝ × ℝ) := (Ioc 0 T) ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  let w := fun z : ℝ × ℝ => p z-r z
  let V := S.indicator v
  let W := S.indicator w
  have hw : MemLp w 2 ((volume.restrict (Ioc 0 T)).prod volume) := hp2.sub hr2
  have hV : MemLp V 2 (volume.prod volume) := by
    apply (memLp_indicator_iff_restrict hS).mpr
    simpa only [S, ← Measure.restrict_prod_eq_prod_univ] using hv
  have hW : MemLp W 2 (volume.prod volume) := by
    apply (memLp_indicator_iff_restrict hS).mpr
    simpa only [S, ← Measure.restrict_prod_eq_prod_univ] using hw
  have hVm : Measurable V := hvm.indicator hS
  have hWm : Measurable W := (hp.sub hr).indicator hS
  have hVeq (s x : ℝ) (hs : s∈Ioc 0 T) : V (s,x)=v (s,x) :=
    indicator_of_mem (show (s,x) ∈ S from ⟨hs,mem_univ x⟩) _
  have hWeq (s x : ℝ) (hs : s∈Ioc 0 T) : W (s,x)=w (s,x) :=
    indicator_of_mem (show (s,x) ∈ S from ⟨hs,mem_univ x⟩) _
  let u := fun z : ℝ × ℝ => scalarResolventPotential (q z.1) z.2-scalarResolventPotential (ν z.1) z.2
  let C := fun z : ℝ × ℝ => scalarResolventCrossEnergy (q z.1) (ν z.1) (q z.2) (ν z.2)
  let E := fun s => scalarResolventEnergy (q s) (ν s)
  let Good := fun s : ℝ => Integrable (fun x => p (s,x)) ∧ Integrable (fun x => r (s,x)) ∧
    volume.withDensity (fun x => ENNReal.ofReal (p (s,x)))=(q s : Measure ℝ) ∧
    volume.withDensity (fun x => ENNReal.ofReal (r (s,x)))=(ν s : Measure ℝ) ∧
    MemLp (fun x => w (s,x)) 2 volume
  have hgood : ∀ᵐ s ∂volume.restrict (Ioc 0 T),Good s := by
    have hs := hw.integrable_sq.prod_right_ae
    filter_upwards [hpi,hri,hdenp,hdenr,hs] with s hi hj hd he hs
    refine ⟨hi,hj,hd,he,?_⟩
    exact (memLp_two_iff_integrable_sq
      ((hp.sub hr).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hs
  have hgoodall : ∀ᵐ s ∂volume,s∈Ioc 0 T → Good s :=
    (ae_restrict_iff' measurableSet_Ioc).mp hgood
  have hu (s : ℝ) (_hs : s∈Icc 0 T) : MemLp (fun x => u (s,x)) 2 volume :=
    (scalarResolventPotential_memLp_two (q s)).sub (scalarResolventPotential_memLp_two (ν s))
  have hpair (s t : ℝ) (ht : Good t) : C (s,t)=∫ x,u (s,x)*w (t,x) :=
    scalarResolventCrossEnergy_eq_density _ _ _ _ _ _
      (hp.comp (measurable_const.prodMk measurable_id))
      (hr.comp (measurable_const.prodMk measurable_id))
      (fun x => hp0 (t,x)) (fun x => hr0 (t,x)) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
  have hchain := continuous_energy_chain_of_L2_increments E
    (scalarResolventEnergy_continuous.comp (hq.prodMk hν)) V W hVm hWm hV hW
    a b (T-b) hab.le (sub_pos.mpr hbT) (by
      intro h hh hsmall
      have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hgoodall
      filter_upwards [ae_restrict_of_ae hgoodall,ae_restrict_of_ae hshift,
        ae_restrict_mem measurableSet_Ioc] with t ht htshift htab
      have htT : t∈Ioc 0 T := ⟨ha.trans htab.1,htab.2.trans hbT.le⟩
      have hthT : t+h∈Ioc 0 T := by constructor <;> linarith [htT.1,htab.2]
      have htgood : Good t := ht htT
      have hthgood : Good (t+h) := htshift hthT
      have h1 := scalar_primitive_L2_pairing_difference u v T hu hv hprimitive
        (fun x => w (t+h,x)) hthgood.2.2.2.2 t (t+h) ⟨htT.1.le,htT.2⟩ ⟨hthT.1.le,hthT.2⟩
      have h0 := scalar_primitive_L2_pairing_difference u v T hu hv hprimitive
        (fun x => w (t,x)) htgood.2.2.2.2 t (t+h) ⟨htT.1.le,htT.2⟩ ⟨hthT.1.le,hthT.2⟩
      rw [← hpair (t+h) (t+h) hthgood,← hpair t (t+h) hthgood] at h1
      rw [← hpair (t+h) t htgood,← hpair t t htgood] at h0
      have hsym : C (t,t+h)=C (t+h,t) := scalarResolventCrossEnergy_symm _ _ _ _
      rw [hsym] at h1
      have hinc : E (t+h)-E t=(∫ s in t..t+h,∫ x,v (s,x)*w (t+h,x))+
          ∫ s in t..t+h,∫ x,v (s,x)*w (t,x) := by
        change C (t+h,t+h)-C (t,t)=_
        linarith
      rw [hinc]
      congr 1 <;> apply intervalIntegral.integral_congr <;> intro s hs
      · rw [uIcc_of_le (by linarith : t≤t+h)] at hs
        have hsT : s∈Ioc 0 T := ⟨htT.1.trans_le hs.1,hs.2.trans hthT.2⟩
        simp only [hVeq s _ hsT,hWeq (t+h) _ hthT]
      · rw [uIcc_of_le (by linarith : t≤t+h)] at hs
        have hsT : s∈Ioc 0 T := ⟨htT.1.trans_le hs.1,hs.2.trans hthT.2⟩
        simp only [hVeq s _ hsT,hWeq t _ htT])
  change E b-E a=_
  rw [hchain]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hab.le] at hs
  have hsT : s∈Ioc 0 T := ⟨ha.trans_le hs.1,hs.2.trans hbT.le⟩
  simp only [hVeq s _ hsT,hWeq s _ hsT,w]

end
end LSV
