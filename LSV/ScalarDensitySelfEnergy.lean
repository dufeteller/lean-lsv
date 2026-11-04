import LSV.ScalarDensityEnergyChain
import LSV.ScalarResolventEnergyPairing

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Single-law counterpart of the existing symmetric energy chain. The
initial law is permitted here because this lemma is used after spatial smoothing. -/
theorem scalar_density_self_energy_chain
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (p v : ℝ × ℝ → ℝ) (hp : Measurable p) (hp0 : ∀ z,0≤p z)
    (T M A : ℝ) (hT : 0<T) (hM : 0≤M)
    (hpi : ∀ s∈Icc 0 T, Integrable (fun x => p (s,x)))
    (hden : ∀ s∈Icc 0 T,volume.withDensity (fun x => ENNReal.ofReal (p (s,x)))=(q s : Measure ℝ))
    (hpb : ∀ s∈Icc 0 T,∀ᵐ x ∂volume,p (s,x)≤M)
    (hv : Integrable v ((volume.restrict (Ioc 0 T)).prod volume))
    (hvi : ∀ s∈Icc 0 T,Integrable (fun x => v (s,x)))
    (hvb : ∀ s∈Icc 0 T,(∫ x,‖v (s,x)‖)≤A)
    (hprimitive : ∀ s∈Icc 0 T,
      (fun x => scalarResolventPotential (q s) x) =ᵐ[volume]
      (fun x => scalarResolventPotential (q 0) x+∫ z in 0..s,v (z,x))) :
    scalarResolventPairing (q T) (q T)-scalarResolventPairing (q 0) (q 0)=
      2*∫ s in 0..T,∫ x,v (s,x)*p (s,x) := by
  let u := fun z : ℝ × ℝ => scalarResolventPotential (q z.1) z.2
  let C := fun z : ℝ × ℝ => scalarResolventPairing (q z.1) (q z.2)
  let g := fun z : ℝ × ℝ => ∫ x,v (z.1,x)*p (z.2,x)
  have hpm (s : ℝ) : Measurable (fun x => p (s,x)) := hp.comp (measurable_const.prodMk measurable_id)
  have hpn (s : ℝ) (hs : s∈Icc 0 T) : ∀ᵐ x ∂volume,‖p (s,x)‖≤M := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hp0 _)] using hpb s hs
  have hui (s : ℝ) : Integrable (fun x => u (s,x)) := (scalarResolventPotential_integrable_mass (q s)).1
  have hC (s z : ℝ) (hz : z∈Icc 0 T) : C (s,z)=∫ x,u (s,x)*p (z,x) := by
    rw [show C (s,z)=scalarResolventPairing (q z) (q s) from scalarResolventPairing_symm _ _,
      scalarResolventPairing_eq_potential,← hden z hz,
      integral_withDensity_ofReal _ _ (hpm z).aemeasurable (ae_of_all _ (fun x => hp0 (z,x)))]
    simp only [u,mul_comm]
  have hgi (z : ℝ) (hz : z∈Icc 0 T) : IntegrableOn (fun s => g (s,z)) (Ioc 0 T) := by
    exact (hv.mul_bdd ((hpm z).comp measurable_snd).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_snd.ae (hpn z hz))).integral_prod_left
  have hcolumn (z : ℝ) (hz : z∈Icc 0 T) (s : ℝ) (hs : s∈Icc 0 T)
      (b : ℝ) (hb : b∈Icc 0 T) : C (b,z)-C (s,z)=∫ a in s..b,g (a,z) := by
    have hI (a : ℝ) (ha : a∈Icc 0 T) : IntervalIntegrable (fun b => g (b,z)) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1).mpr
        ((hgi z hz).mono_set (Ioc_subset_Ioc_right ha.2))
    have h1 := scalar_primitive_bounded_pairing u v T (fun a _ => hui a) hv hprimitive
      (fun x => p (z,x)) (hpm z) M (hpn z hz) b hb
    have h2 := scalar_primitive_bounded_pairing u v T (fun a _ => hui a) hv hprimitive
      (fun x => p (z,x)) (hpm z) M (hpn z hz) s hs
    rw [hC b z hz,hC s z hz]
    have hd := intervalIntegral.integral_interval_sub_left (hI b hb) (hI s hs)
    change (∫ a in 0..b,g (a,z))-(∫ a in 0..s,g (a,z))=∫ a in s..b,g (a,z) at hd
    dsimp only [g] at hd
    linarith
  have hgc (s : ℝ) (hs : s∈Icc 0 T) : ContinuousOn (fun z => g (s,z)) (Icc 0 T) :=
    scalar_L1_density_pairing_continuousOn q hq p hp hp0 (Icc 0 T) M hM hpb hden
      (fun x => v (s,x)) (hvi s hs)
  exact symmetric_energy_chain_interval C g 0 T (M*A) hT
    (fun s _ z _ => scalarResolventPairing_symm _ _)
    (fun z hz => (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hgi z hz)) hgc
    (fun s hs z hz => (scalar_bounded_density_pairing_bound (fun x => v (s,x))
      (fun x => p (z,x)) M (hvi s hs) (hpm z).aestronglyMeasurable (hpn z hz)).2.trans
        (mul_le_mul_of_nonneg_left (hvb s hs) hM)) hcolumn

/-- Spatial source identity for the self-energy, with the actual time field
and actual density of the same law. -/
theorem scalarResolventTimeField_self_pairing
    (μ : ProbabilityMeasure ℝ) (p f : ℝ → ℝ) (hp : Measurable p)
    (hp0 : ∀ x,0≤p x) (hpi : Integrable p) (hp2 : MemLp p 2 volume)
    (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hμ : volume.withDensity (fun x => ENNReal.ofReal (p x))=(μ : Measure ℝ)) :
    2*(∫ x,scalarResolventTimeField f x*p x)=
      ∫ x,f x*(scalarResolventTransportPotential μ x-p x) := by
  have hG := scalarResolventAdjoint_test_integrable f p hf hpi
  have hfp : Integrable (fun x => f x*p x) := hf2.integrable_mul hp2
  have he := scalarResolventAdjoint_pairing f p hf hpi
  simp_rw [scalarResolvent_density_transport μ p hp hp0 hpi hμ] at he
  have hfv : Integrable (fun x => f x*scalarResolventTransportPotential μ x) :=
    hf2.integrable_mul (scalarResolventTransportPotential_memLp_two μ)
  have hid : (fun x => scalarResolventTimeField f x*p x)=
      (fun x => (scalarResolventAdjoint f x*p x-f x*p x)/2) := by
    funext x; dsimp [scalarResolventTimeField]; ring
  rw [hid,integral_div,integral_sub hG hfp,he]
  simp_rw [mul_sub]
  rw [integral_sub hfv hfp]
  ring

/-- Uniform transport bound for a positive law. The a.e. kernel identity
is not used here, so even atomic laws are allowed. -/
theorem scalarResolventTransportPotential_bound (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    |scalarResolventTransportPotential μ x|≤1 := by
  have hu := scalarResolventPotential_bounds μ x
  have hg := scalarResolventFeaturePotential_bounds μ x
  unfold scalarResolventTransportPotential scalarResolventPotentialGradient
  rw [abs_le]
  constructor <;> linarith [hu.1,hu.2,hg.1,hg.2]

/-- Coercive self-energy form. Its constant is the flux mass, and does not
involve derivatives or upper bounds of the density. -/
theorem scalarResolvent_self_form_bound
    (μ : ProbabilityMeasure ℝ) (p f : ℝ → ℝ)
    (hp : MemLp p 2 volume) (hf : MemLp f 2 volume) (hfi : Integrable f)
    (hp0 : ∀ x,0≤p x) (hf0 : ∀ x,0≤f x)
    (amin : ℝ) (hdom : ∀ x,amin*p x≤f x) :
    Integrable (fun x => f x*(scalarResolventTransportPotential μ x-p x)) ∧
    (∫ x,f x*(scalarResolventTransportPotential μ x-p x))+amin*(∫ x,p x^2)≤∫ x,f x := by
  have hi : Integrable (fun x => f x*(scalarResolventTransportPotential μ x-p x)) :=
    hf.integrable_mul ((scalarResolventTransportPotential_memLp_two μ).sub hp)
  have hs := (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
  have hr : Integrable (fun x => f x-amin*p x^2) := hfi.sub (hs.const_mul amin)
  have hh := integral_mono hi hr (fun x => by
    have ht := (le_abs_self (scalarResolventTransportPotential μ x)).trans
      (scalarResolventTransportPotential_bound μ x)
    have h1 := mul_le_mul_of_nonneg_left ht (hf0 x)
    have h2 := mul_le_mul_of_nonneg_right (hdom x) (hp0 x)
    nlinarith)
  rw [integral_sub hfi (hs.const_mul amin),integral_const_mul] at hh
  exact ⟨hi,by linarith⟩

end
end LSV
