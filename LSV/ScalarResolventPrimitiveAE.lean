import LSV.ScalarResolventPrimitive

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- L1 of the actual price flux up to zero follows from mass one and
bounded a, independently of the initial probability's moments. -/
theorem scalar_density_flux_spacetime_L1_ae (a p : ℝ × ℝ → ℝ) (T A : ℝ)
    (ha : Measurable a) (hp : Measurable p) (hp0 : ∀ z,0≤p z)
    (hb : ∀ t∈Ioc 0 T, ∀ x, |a (t,x)|≤A)
    (hs : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1) :
    Integrable (fun z=>a z*p z) ((volume.restrict (Ioc 0 T)).prod volume) := by
  have hpi : Integrable p ((volume.restrict (Ioc 0 T)).prod volume) := by
    apply (integrable_prod_iff hp.aestronglyMeasurable).mpr
    refine ⟨hs.mono (fun _ ht=>ht.1),?_⟩
    apply (integrable_const (1:ℝ)).congr
    filter_upwards [hs] with t ht
    simp only [Real.norm_eq_abs,abs_of_nonneg (hp0 _)]
    exact ht.2.symm
  have ha' : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), ‖a z‖≤A := by
    have ht : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume),z.1∈Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    exact ht.mono (fun z hz=>by simpa only [Real.norm_eq_abs] using hb z.1 hz z.2)
  simpa only [mul_comm] using hpi.mul_bdd ha.aestronglyMeasurable ha'

/-- The constructed resolvent has a genuine time primitive in L1 space.
The initial value is its potential, so singular initial laws are allowed. -/
theorem scalar_resolvent_time_primitive_ae
    (q : ℝ → ProbabilityMeasure ℝ) (a p : ℝ × ℝ → ℝ) (T A : ℝ)
    (ha : Measurable a) (hp : Measurable p) (hp0 : ∀ z,0≤p z)
    (hb : ∀ t∈Ioc 0 T, ∀ x, |a (t,x)|≤A)
    (hs : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1)
    (he : HasScalarDensityResolventEvolution q a p T) :
    Integrable (fun z : ℝ × ℝ => scalarResolventTimeField (fun y=>a (z.1,y)*p (z.1,y)) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
    ∀ t∈Icc 0 T, (fun x=>scalarResolventPotential (q t) x) =ᵐ[volume]
      (fun x=>scalarResolventPotential (q 0) x+
        ∫ s in 0..t,scalarResolventTimeField (fun y=>a (s,y)*p (s,y)) x) := by
  have hv := scalarResolventTimeField_spacetime_L1 (fun z=>a z*p z) _ (ha.mul hp)
    (scalar_density_flux_spacetime_L1_ae a p T A ha hp hp0 hb hs)
  refine ⟨hv,?_⟩
  apply scalar_tested_evolution_primitive (fun z => scalarResolventPotential (q z.1) z.2) _ T
    (fun t _ => (scalarResolventPotential_integrable_mass (q t)).1) hv
  intro φ hφ hk t ht
  exact (he.2 φ hφ hk).2 t ht


end
end LSV
