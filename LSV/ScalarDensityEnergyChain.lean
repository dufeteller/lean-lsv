import LSV.ScalarResolventCrossEnergy
import LSV.SymmetricEnergyChain

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Temporal energy identity for the actual kernel energy of two density
curves. The primitive is a previously established consequence of the PDE.
All bounds are on a positive-time interval, allowing singular initial laws. -/
theorem scalar_density_energy_chain_interval
    (q ν : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hν : Continuous ν)
    (p r v : ℝ × ℝ → ℝ) (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ z,0≤p z) (hr0 : ∀ z,0≤r z)
    (T δ t M A : ℝ) (hδ : 0<δ) (hδt : δ<t) (htT : t≤T) (hM : 0≤M)
    (hpi : ∀ s∈Ioc 0 T, Integrable (fun x=>p (s,x)))
    (hri : ∀ s∈Ioc 0 T, Integrable (fun x=>r (s,x)))
    (hdenp : ∀ s∈Ioc 0 T,volume.withDensity (fun x=>ENNReal.ofReal (p (s,x)))=(q s : Measure ℝ))
    (hdenr : ∀ s∈Ioc 0 T,volume.withDensity (fun x=>ENNReal.ofReal (r (s,x)))=(ν s : Measure ℝ))
    (hpb : ∀ s∈Icc δ t,∀ᵐ x ∂volume,p (s,x)≤M)
    (hrb : ∀ s∈Icc δ t,∀ᵐ x ∂volume,r (s,x)≤M)
    (hv : Integrable v ((volume.restrict (Ioc 0 T)).prod volume))
    (hvi : ∀ s∈Icc δ t,Integrable (fun x=>v (s,x)))
    (hvbound : ∀ s∈Icc δ t,(∫ x,‖v (s,x)‖)≤A)
    (hprimitive : ∀ s∈Icc 0 T,
      (fun x=>scalarResolventPotential (q s) x-scalarResolventPotential (ν s) x) =ᵐ[volume]
      (fun x=>scalarResolventPotential (q 0) x-scalarResolventPotential (ν 0) x+
        ∫ z in 0..s,v (z,x))) :
    scalarResolventEnergy (q t) (ν t)-scalarResolventEnergy (q δ) (ν δ)=
      2*∫ s in δ..t,∫ x,v (s,x)*(p (s,x)-r (s,x)) := by
  let u := fun z : ℝ × ℝ=>scalarResolventPotential (q z.1) z.2-scalarResolventPotential (ν z.1) z.2
  let w := fun z : ℝ × ℝ=>p z-r z
  let C := fun z : ℝ × ℝ=>scalarResolventCrossEnergy (q z.1) (ν z.1) (q z.2) (ν z.2)
  let g := fun z : ℝ × ℝ=>∫ x,v (z.1,x)*w (z.2,x)
  have hmem (s : ℝ) (hs : s∈Icc δ t) : s∈Ioc 0 T := ⟨hδ.trans_le hs.1,hs.2.trans htT⟩
  have hpm (s : ℝ) : Measurable (fun x=>p (s,x)) := hp.comp (measurable_const.prodMk measurable_id)
  have hrm (s : ℝ) : Measurable (fun x=>r (s,x)) := hr.comp (measurable_const.prodMk measurable_id)
  have hwm (s : ℝ) : Measurable (fun x=>w (s,x)) := (hpm s).sub (hrm s)
  have hwb (s : ℝ) (hs : s∈Icc δ t) : ∀ᵐ x ∂volume, ‖w (s,x)‖≤2*M := by
    filter_upwards [hpb s hs,hrb s hs] with x hx hy
    change |p (s,x)-r (s,x)|≤2*M
    rw [abs_le]
    constructor <;> linarith [hp0 (s,x),hr0 (s,x)]
  have hui (s : ℝ) : Integrable (fun x=>u (s,x)) :=
    (scalarResolventPotential_integrable_mass (q s)).1.sub (scalarResolventPotential_integrable_mass (ν s)).1
  have hC (s z : ℝ) (hz : z∈Icc δ t) : C (s,z)=∫ x,u (s,x)*w (z,x) :=
    scalarResolventCrossEnergy_eq_density _ _ _ _ _ _ (hpm z) (hrm z)
      (fun x=>hp0 (z,x)) (fun x=>hr0 (z,x)) (hpi z (hmem z hz)) (hri z (hmem z hz))
      (hdenp z (hmem z hz)) (hdenr z (hmem z hz))
  have hgi (z : ℝ) (hz : z∈Icc δ t) : IntegrableOn (fun s=>g (s,z)) (Ioc 0 T) := by
    have hvw := hv.mul_bdd ((hwm z).comp measurable_snd).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_snd.ae (hwb z hz))
    exact hvw.integral_prod_left
  have hcolumn (z : ℝ) (hz : z∈Icc δ t) (s : ℝ) (hs : s∈Icc δ t)
      (b : ℝ) (hb : b∈Icc δ t) : C (b,z)-C (s,z)=∫ a in s..b,g (a,z) := by
    have hI (a : ℝ) (ha : a∈Icc δ t) : IntervalIntegrable (fun b=>g (b,z)) volume 0 a := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hmem a ha).1.le).mpr
      exact (hgi z hz).mono_set (Ioc_subset_Ioc_right (hmem a ha).2)
    have h1 := scalar_primitive_bounded_pairing u v T (fun a _=>hui a) hv hprimitive
      (fun x=>w (z,x)) (hwm z) (2*M) (hwb z hz) b ⟨(hmem b hb).1.le,(hmem b hb).2⟩
    have h2 := scalar_primitive_bounded_pairing u v T (fun a _=>hui a) hv hprimitive
      (fun x=>w (z,x)) (hwm z) (2*M) (hwb z hz) s ⟨(hmem s hs).1.le,(hmem s hs).2⟩
    rw [hC b z hz,hC s z hz]
    have hd := intervalIntegral.integral_interval_sub_left (hI b hb) (hI s hs)
    change (∫ a in 0..b,g (a,z))-(∫ a in 0..s,g (a,z))=∫ a in s..b,g (a,z) at hd
    dsimp only [g] at hd
    linarith
  have hgc (s : ℝ) (hs : s∈Icc δ t) : ContinuousOn (fun z=>g (s,z)) (Icc δ t) := by
    have hc1 := scalar_L1_density_pairing_continuousOn q hq p hp hp0 (Icc δ t) M hM hpb
      (fun z hz=>hdenp z (hmem z hz)) (fun x=>v (s,x)) (hvi s hs)
    have hc2 := scalar_L1_density_pairing_continuousOn ν hν r hr hr0 (Icc δ t) M hM hrb
      (fun z hz=>hdenr z (hmem z hz)) (fun x=>v (s,x)) (hvi s hs)
    apply (hc1.sub hc2).congr
    intro z hz
    change (∫ x,v (s,x)*(p (z,x)-r (z,x)))=(∫ x,v (s,x)*p (z,x))-(∫ x,v (s,x)*r (z,x))
    simp_rw [mul_sub]
    apply integral_sub
    · apply (hvi s hs).mul_bdd (hpm z).aestronglyMeasurable
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hp0 _)] using hpb z hz
    · apply (hvi s hs).mul_bdd (hrm z).aestronglyMeasurable
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hr0 _)] using hrb z hz
  have hh := symmetric_energy_chain_interval C g δ t (2*M*A) hδt
    (fun s _ z _=>scalarResolventCrossEnergy_symm _ _ _ _)
    (fun z hz=>(intervalIntegrable_iff_integrableOn_Ioc_of_le hδt.le).mpr
      ((hgi z hz).mono_set (Ioc_subset_Ioc hδ.le htT))) hgc
    (fun s hs z hz=>(scalar_bounded_density_pairing_bound (fun x=>v (s,x)) (fun x=>w (z,x))
      (2*M) (hvi s hs) (hwm z).aestronglyMeasurable (hwb z hz)).2.trans
      (mul_le_mul_of_nonneg_left (hvbound s hs) (by positivity))) hcolumn
  exact hh

end
end LSV
