import LSV.ScalarResolventDensityDerivatives
import LSV.ScalarResolventGronwall

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarResolventPairing_bounds (μ ν : ProbabilityMeasure ℝ) :
    0 ≤ scalarResolventPairing μ ν ∧ scalarResolventPairing μ ν ≤ 1/2 := by
  rw [scalarResolventPairing_eq_potential]
  refine ⟨integral_nonneg (fun x => (scalarResolventPotential_bounds ν x).1), ?_⟩
  have hh := integral_mono ((scalarResolventPotentialBCF ν).integrable (μ : Measure ℝ))
    (integrable_const (1/2:ℝ)) (fun x => (scalarResolventPotential_bounds ν x).2)
  simpa [scalarResolventPotentialBCF] using hh

theorem scalarResolventEnergy_le_one (μ ν : ProbabilityMeasure ℝ) :
    scalarResolventEnergy μ ν ≤ 1 := by
  unfold scalarResolventEnergy
  linarith [(scalarResolventPairing_bounds μ μ).2, (scalarResolventPairing_bounds ν ν).2,
    (scalarResolventPairing_bounds μ ν).1, (scalarResolventPairing_bounds ν μ).1]

/-- The continuous energy of the two laws equals the L2-duality expression
for their actual densities. In particular it is this energy, with its
already proved initial trace, that must enter the temporal chain rule. -/
theorem scalarResolventEnergy_eq_density_difference
    (μ ν : ProbabilityMeasure ℝ) (p r : ℝ → ℝ)
    (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ x, 0 ≤ p x) (hr0 : ∀ x, 0 ≤ r x)
    (hpi : Integrable p) (hri : Integrable r)
    (hμ : volume.withDensity (fun x => ENNReal.ofReal (p x)) = (μ : Measure ℝ))
    (hν : volume.withDensity (fun x => ENNReal.ofReal (r x)) = (ν : Measure ℝ)) :
    scalarResolventEnergy μ ν = ∫ x, (p x-r x)*
      (scalarResolventPotential μ x-scalarResolventPotential ν x) := by
  let u := fun x => scalarResolventPotential μ x-scalarResolventPotential ν x
  have hu : Continuous u := (scalarResolventPotential_continuous μ).sub
    (scalarResolventPotential_continuous ν)
  have hb (x : ℝ) : ‖u x‖ ≤ 1 := by
    change |scalarResolventPotential μ x-scalarResolventPotential ν x| ≤ 1
    rw [abs_le]
    have hm := scalarResolventPotential_bounds μ x
    have hn := scalarResolventPotential_bounds ν x
    constructor <;> linarith [hm.1,hm.2,hn.1,hn.2]
  have hpu : Integrable (fun x => p x*u x) :=
    hpi.mul_bdd hu.aestronglyMeasurable (ae_of_all _ hb)
  have hru : Integrable (fun x => r x*u x) :=
    hri.mul_bdd hu.aestronglyMeasurable (ae_of_all _ hb)
  rw [scalarResolventEnergy_eq_potential_difference, ← hμ, ← hν,
    integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hp0),
    integral_withDensity_ofReal _ _ hr.aemeasurable (ae_of_all _ hr0)]
  change (∫ x,p x*u x)-(∫ x,r x*u x) = ∫ x,(p x-r x)*u x
  rw [← integral_sub hpu hru]
  exact integral_congr_ae (ae_of_all _ (fun x => (sub_mul _ _ _).symm))

/-- If the full temporal energy identity is established, the already proved
spatial form bound and Gronwall imply equality at every time. Its premise
`hevolution` is deliberately explicit; it is NOT a consequence asserted by
this lemma and must be proved from the PDE before using this for uniqueness. -/
theorem scalarResolvent_unique_of_energy_evolution
    (μ ν : ℝ → ProbabilityMeasure ℝ) (hμ : Continuous μ) (hν : Continuous ν)
    (a w : ℝ × ℝ → ℝ) (ha : Measurable a)
    (T amin amax : ℝ) (hmin : 0 ≤ amin)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, amin ≤ a (t,x) ∧ a (t,x) ≤ amax)
    (hw : ∀ᵐ t ∂volume.restrict (Icc 0 T), MemLp (fun x => w (t,x)) 2 volume)
    (hzero : μ 0 = ν 0)
    (hsource : IntegrableOn (fun t => ∫ x, a (t,x)*w (t,x)*
      (scalarResolventTransportPotential (μ t) x-
        scalarResolventTransportPotential (ν t) x-w (t,x))) (Icc 0 T))
    (hevolution : ∀ t ∈ Icc 0 T,
      scalarResolventEnergy (μ t) (ν t)-scalarResolventEnergy (μ 0) (ν 0) =
        ∫ s in 0..t, ∫ x, a (s,x)*w (s,x)*
          (scalarResolventTransportPotential (μ s) x-
            scalarResolventTransportPotential (ν s) x-w (s,x))) :
    ∀ t ∈ Icc 0 T, μ t = ν t := by
  apply scalarResolvent_laws_equal_of_integrated_energy_bound μ ν hμ hν T (5*amax) hzero
  intro t ht
  have hR : IntervalIntegrable (fun s => ∫ x, a (s,x)*w (s,x)*
      (scalarResolventTransportPotential (μ s) x-
        scalarResolventTransportPotential (ν s) x-w (s,x))) volume 0 t := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hsource.mono_set (Icc_subset_Icc_right ht.2)
  have hE : Continuous (fun s => 5*amax*scalarResolventEnergy (μ s) (ν s)) :=
    (scalarResolventEnergy_continuous.comp (hμ.prodMk hν)).const_mul (5*amax)
  have hle := intervalIntegral.integral_mono_ae_restrict ht.1 hR (hE.intervalIntegrable 0 t) (by
    have hw' := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hw
    filter_upwards [hw',ae_restrict_mem measurableSet_Icc] with s hws hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    have hf := scalarResolvent_generator_form_bound (μ s) (ν s)
      (fun x => w (s,x)) (fun x => a (s,x)) hws
      (ha.comp (measurable_const.prodMk measurable_id)) amin amax hmin (hb s hsT)
    have hnonneg : 0 ≤ amin/2*(∫ x,w (s,x)^2) :=
      mul_nonneg (by positivity) (integral_nonneg (fun x => sq_nonneg _))
    linarith [hf.2])
  rw [intervalIntegral.integral_const_mul] at hle
  linarith [hevolution t ht]

end
end LSV
