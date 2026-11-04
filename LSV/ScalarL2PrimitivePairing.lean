import LSV.ScalarResolventCrossEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An L2 space-time primitive can be paired with every L2 spatial test.
Neither the test nor the density is required to be essentially bounded.
The product is integrable by Cauchy--Schwarz on the actual product measure. -/
theorem scalar_primitive_L2_pairing
    (u v : ℝ × ℝ → ℝ) (T : ℝ)
    (hu : ∀ t∈Icc 0 T,MemLp (fun x => u (t,x)) 2 volume)
    (hv : MemLp v 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (he : ∀ t∈Icc 0 T,(fun x => u (t,x)) =ᵐ[volume]
      (fun x => u (0,x)+∫ s in 0..t,v (s,x)))
    (φ : ℝ → ℝ) (hφ : MemLp φ 2 volume) (t : ℝ) (ht : t∈Icc 0 T) :
    (∫ x,u (t,x)*φ x)-(∫ x,u (0,x)*φ x)=∫ s in 0..t,∫ x,v (s,x)*φ x := by
  have hv' : MemLp v 2 ((volume.restrict (Ioc 0 t)).prod volume) :=
    hv.mono_measure (Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  have hprod : Integrable (fun z : ℝ × ℝ => v z*φ z.2)
      ((volume.restrict (Ioc 0 t)).prod volume) :=
    hv'.integrable_mul (hφ.comp_snd (volume.restrict (Ioc 0 t)))
  have hP : Integrable (fun x => (∫ s in 0..t,v (s,x))*φ x) := by
    simpa only [intervalIntegral.integral_of_le ht.1,integral_mul_const] using
      hprod.integral_prod_right
  have h0 : Integrable (fun x => u (0,x)*φ x) :=
    (hu 0 ⟨le_rfl,ht.1.trans ht.2⟩).integrable_mul hφ
  have hsum : (∫ x,u (t,x)*φ x)=(∫ x,u (0,x)*φ x)+
      ∫ x,(∫ s in 0..t,v (s,x))*φ x := by
    rw [← integral_add h0 hP]
    apply integral_congr_ae
    filter_upwards [he t ht] with x hx
    rw [hx,add_mul]
  have hfub : (∫ x,(∫ s in 0..t,v (s,x))*φ x)=∫ s in 0..t,∫ x,v (s,x)*φ x := by
    simp only [intervalIntegral.integral_of_le ht.1,← integral_mul_const]
    exact (integral_integral_swap hprod).symm
  rw [hfub] at hsum
  linarith

/-- The difference of two primitive pairings, with arbitrary endpoints.
This form is used by the finite-difference proof of the energy chain. -/
theorem scalar_primitive_L2_pairing_difference
    (u v : ℝ × ℝ → ℝ) (T : ℝ)
    (hu : ∀ t∈Icc 0 T,MemLp (fun x => u (t,x)) 2 volume)
    (hv : MemLp v 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (he : ∀ t∈Icc 0 T,(fun x => u (t,x)) =ᵐ[volume]
      (fun x => u (0,x)+∫ s in 0..t,v (s,x)))
    (φ : ℝ → ℝ) (hφ : MemLp φ 2 volume)
    (s t : ℝ) (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) :
    (∫ x,u (t,x)*φ x)-(∫ x,u (s,x)*φ x)=∫ a in s..t,∫ x,v (a,x)*φ x := by
  have hprod : Integrable (fun z : ℝ × ℝ => v z*φ z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) :=
    hv.integrable_mul (hφ.comp_snd (volume.restrict (Ioc 0 T)))
  have hgi : IntegrableOn (fun s => ∫ x,v (s,x)*φ x) (Ioc 0 T) :=
    hprod.integral_prod_left
  have hi (a : ℝ) (ha : a∈Icc 0 T) :
      IntervalIntegrable (fun s => ∫ x,v (s,x)*φ x) volume 0 a := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1).mpr
    exact hgi.mono_set (Ioc_subset_Ioc_right ha.2)
  have h1 := scalar_primitive_L2_pairing u v T hu hv he φ hφ t ht
  have h2 := scalar_primitive_L2_pairing u v T hu hv he φ hφ s hs
  have hd := intervalIntegral.integral_interval_sub_left (hi t ht) (hi s hs)
  linarith

/-- Exact two-time energy difference from the PDE primitive and symmetry.
Only the two selected density slices need be L2. A space-time L2 estimate
provides such slices almost everywhere; a uniform L-infinity bound is not
used. No time energy identity is assumed in this result. -/
theorem scalar_density_energy_two_time_L2
    (q ν : ℝ → ProbabilityMeasure ℝ)
    (p r v : ℝ × ℝ → ℝ) (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ z,0≤p z) (hr0 : ∀ z,0≤r z) (T : ℝ)
    (hpi : ∀ s∈Ioc 0 T,Integrable (fun x => p (s,x)))
    (hri : ∀ s∈Ioc 0 T,Integrable (fun x => r (s,x)))
    (hdenp : ∀ s∈Ioc 0 T,volume.withDensity (fun x => ENNReal.ofReal (p (s,x)))=(q s : Measure ℝ))
    (hdenr : ∀ s∈Ioc 0 T,volume.withDensity (fun x => ENNReal.ofReal (r (s,x)))=(ν s : Measure ℝ))
    (hv : MemLp v 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hprimitive : ∀ s∈Icc 0 T,
      (fun x => scalarResolventPotential (q s) x-scalarResolventPotential (ν s) x) =ᵐ[volume]
      (fun x => scalarResolventPotential (q 0) x-scalarResolventPotential (ν 0) x+
        ∫ z in 0..s,v (z,x)))
    (s t : ℝ) (hs : s∈Ioc 0 T) (ht : t∈Ioc 0 T)
    (hws : MemLp (fun x => p (s,x)-r (s,x)) 2 volume)
    (hwt : MemLp (fun x => p (t,x)-r (t,x)) 2 volume) :
    scalarResolventEnergy (q t) (ν t)-scalarResolventEnergy (q s) (ν s)=
      ∫ a in s..t,∫ x,v (a,x)*((p (t,x)-r (t,x))+(p (s,x)-r (s,x))) := by
  let u := fun z : ℝ × ℝ => scalarResolventPotential (q z.1) z.2-scalarResolventPotential (ν z.1) z.2
  let w := fun z : ℝ × ℝ => p z-r z
  have hu (a : ℝ) (_ha : a∈Icc 0 T) : MemLp (fun x => u (a,x)) 2 volume :=
    (scalarResolventPotential_memLp_two (q a)).sub (scalarResolventPotential_memLp_two (ν a))
  have hpair (a b : ℝ) (hb : b∈Ioc 0 T) :
      scalarResolventCrossEnergy (q a) (ν a) (q b) (ν b)=∫ x,u (a,x)*w (b,x) :=
    scalarResolventCrossEnergy_eq_density _ _ _ _ _ _
      (hp.comp (measurable_const.prodMk measurable_id))
      (hr.comp (measurable_const.prodMk measurable_id))
      (fun x => hp0 (b,x)) (fun x => hr0 (b,x)) (hpi b hb) (hri b hb) (hdenp b hb) (hdenr b hb)
  have hh := scalar_primitive_L2_pairing_difference u v T hu hv hprimitive
    (fun x => w (t,x)+w (s,x)) (hwt.add hws) s t ⟨hs.1.le,hs.2⟩ ⟨ht.1.le,ht.2⟩
  have hexpand (a : ℝ) (ha : a∈Icc 0 T) :
      (∫ x,u (a,x)*(w (t,x)+w (s,x)))=
        (∫ x,u (a,x)*w (t,x))+(∫ x,u (a,x)*w (s,x)) := by
    simp_rw [mul_add]
    exact integral_add ((hu a ha).integrable_mul hwt) ((hu a ha).integrable_mul hws)
  rw [hexpand t ⟨ht.1.le,ht.2⟩,hexpand s ⟨hs.1.le,hs.2⟩,
    ← hpair t t ht,← hpair t s hs,← hpair s t ht,← hpair s s hs,
    scalarResolventCrossEnergy_self,scalarResolventCrossEnergy_self,
    scalarResolventCrossEnergy_symm (q s) (ν s) (q t) (ν t)] at hh
  change _=∫ a in s..t,∫ x,v (a,x)*(w (t,x)+w (s,x))
  linarith

/-- Split form of the two-time identity, useful before applying Fubini to
the forward temporal increment. -/
theorem scalar_L2_primitive_symmetric_increment
    (u v w : ℝ × ℝ → ℝ) (C : ℝ × ℝ → ℝ) (T : ℝ)
    (hu : ∀ t∈Icc 0 T,MemLp (fun x => u (t,x)) 2 volume)
    (hv : MemLp v 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (he : ∀ t∈Icc 0 T,(fun x => u (t,x)) =ᵐ[volume]
      (fun x => u (0,x)+∫ a in 0..t,v (a,x)))
    (hsym : ∀ s∈Ioc 0 T,∀ t∈Ioc 0 T,C (s,t)=C (t,s))
    (hpair : ∀ s∈Ioc 0 T,∀ t∈Ioc 0 T,C (s,t)=∫ x,u (s,x)*w (t,x))
    (s t : ℝ) (hs : s∈Ioc 0 T) (ht : t∈Ioc 0 T)
    (hws : MemLp (fun x => w (s,x)) 2 volume)
    (hwt : MemLp (fun x => w (t,x)) 2 volume) :
    C (t,t)-C (s,s)=(∫ a in s..t,∫ x,v (a,x)*w (t,x))+
      ∫ a in s..t,∫ x,v (a,x)*w (s,x) := by
  have h1 := scalar_primitive_L2_pairing_difference u v T hu hv he
    (fun x => w (t,x)) hwt s t ⟨hs.1.le,hs.2⟩ ⟨ht.1.le,ht.2⟩
  have h2 := scalar_primitive_L2_pairing_difference u v T hu hv he
    (fun x => w (s,x)) hws s t ⟨hs.1.le,hs.2⟩ ⟨ht.1.le,ht.2⟩
  rw [← hpair t ht t ht,← hpair s hs t ht,hsym s hs t ht] at h1
  rw [← hpair t ht s hs,← hpair s hs s hs] at h2
  linarith

end
end LSV
