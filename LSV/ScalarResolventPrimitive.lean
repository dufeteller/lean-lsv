import LSV.ScalarResolventTimeL1
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- From all compact smooth spatial tests to the actual integrated field,
at each time. Exceptional spatial sets may depend on that time; no
uncountable intersection is taken. -/
theorem scalar_tested_evolution_primitive
    (u v : ℝ × ℝ → ℝ) (T : ℝ)
    (hu : ∀ t∈Icc 0 T, Integrable (fun x => u (t,x)))
    (hv : Integrable v ((volume.restrict (Ioc 0 T)).prod volume))
    (heq : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ t∈Icc 0 T, (∫ x,u (t,x)*φ x)=(∫ x,u (0,x)*φ x)+
        ∫ s in 0..t, ∫ x,v (s,x)*φ x)
    (t : ℝ) (ht : t∈Icc 0 T) :
    (fun x => u (t,x)) =ᵐ[volume] (fun x => u (0,x)+∫ s in 0..t,v (s,x)) := by
  have hv' : Integrable v ((volume.restrict (Ioc 0 t)).prod volume) :=
    hv.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  have hP : Integrable (fun x => ∫ s in 0..t,v (s,x)) := by
    simpa only [intervalIntegral.integral_of_le ht.1] using hv'.integral_prod_right
  have hu0 := hu 0 ⟨le_rfl,ht.1.trans ht.2⟩
  apply ae_eq_of_integral_contDiff_smul_eq (hu t ht).locallyIntegrable (hu0.add hP).locallyIntegrable
  intro φ hφ hk
  obtain ⟨C,hC⟩ := hφ.continuous.bounded_above_of_compact_support hk
  have hVφ : Integrable (fun z : ℝ × ℝ => v z*φ z.2)
      ((volume.restrict (Ioc 0 t)).prod volume) :=
    hv'.mul_bdd (hφ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ (fun z => hC z.2))
  have huφ := hu0.mul_bdd hφ.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hPφ := hP.mul_bdd hφ.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hfub : (∫ x, (∫ s in 0..t,v (s,x))*φ x)=∫ s in 0..t,∫ x,v (s,x)*φ x := by
    simp only [intervalIntegral.integral_of_le ht.1,← integral_mul_const]
    exact (integral_integral_swap hVφ).symm
  simp only [smul_eq_mul, Pi.add_apply, mul_add]
  rw [integral_add (by simpa only [mul_comm] using huφ) (by simpa only [mul_comm] using hPφ)]
  have hh := heq φ hφ hk t ht
  rw [← hfub] at hh
  simpa only [mul_comm] using hh

/-- L1 of the actual price flux up to zero follows from mass one and
bounded a, independently of the initial probability's moments. -/
theorem scalar_density_flux_spacetime_L1 (a p : ℝ × ℝ → ℝ) (T A : ℝ)
    (ha : Measurable a) (hp : Measurable p) (hp0 : ∀ z,0≤p z)
    (hb : ∀ t∈Ioc 0 T, ∀ x, |a (t,x)|≤A)
    (hs : ∀ t∈Ioc 0 T, Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1) :
    Integrable (fun z=>a z*p z) ((volume.restrict (Ioc 0 T)).prod volume) := by
  have hpi : Integrable p ((volume.restrict (Ioc 0 T)).prod volume) := by
    apply (integrable_prod_iff hp.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono (fun t ht=>(hs t ht).1),?_⟩
    apply (integrable_const (1:ℝ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Real.norm_eq_abs,abs_of_nonneg (hp0 _)]
    exact (hs t ht).2.symm
  have ha' : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume), ‖a z‖≤A := by
    have ht : ∀ᵐ z : ℝ × ℝ ∂((volume.restrict (Ioc 0 T)).prod volume),z.1∈Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    exact ht.mono (fun z hz=>by simpa only [Real.norm_eq_abs] using hb z.1 hz z.2)
  simpa only [mul_comm] using hpi.mul_bdd ha.aestronglyMeasurable ha'

/-- The constructed resolvent has a genuine time primitive in L1 space.
The initial value is its potential, so singular initial laws are allowed. -/
theorem scalar_resolvent_time_primitive
    (q : ℝ → ProbabilityMeasure ℝ) (a p : ℝ × ℝ → ℝ) (T A : ℝ)
    (ha : Measurable a) (hp : Measurable p) (hp0 : ∀ z,0≤p z)
    (hb : ∀ t∈Ioc 0 T, ∀ x, |a (t,x)|≤A)
    (hs : ∀ t∈Ioc 0 T, Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1)
    (he : HasScalarDensityResolventEvolution q a p T) :
    Integrable (fun z : ℝ × ℝ => scalarResolventTimeField (fun y=>a (z.1,y)*p (z.1,y)) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
    ∀ t∈Icc 0 T, (fun x=>scalarResolventPotential (q t) x) =ᵐ[volume]
      (fun x=>scalarResolventPotential (q 0) x+
        ∫ s in 0..t,scalarResolventTimeField (fun y=>a (s,y)*p (s,y)) x) := by
  have hv := scalarResolventTimeField_spacetime_L1 (fun z=>a z*p z) _ (ha.mul hp)
    (scalar_density_flux_spacetime_L1 a p T A ha hp hp0 hb hs)
  refine ⟨hv,?_⟩
  apply scalar_tested_evolution_primitive (fun z => scalarResolventPotential (q z.1) z.2) _ T
    (fun t _ => (scalarResolventPotential_integrable_mass (q t)).1) hv
  intro φ hφ hk t ht
  exact (he.2 φ hφ hk).2 t ht

end
end LSV
