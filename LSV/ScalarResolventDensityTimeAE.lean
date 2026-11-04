import LSV.ScalarResolventDensityTime

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Occupation-density identification, needed only almost everywhere in
time, identifies the actual resolvent source almost everywhere. -/
theorem scalar_resolvent_source_density_ae
    (q : ℝ → ProbabilityMeasure ℝ) (a p : ℝ × ℝ → ℝ) (T : ℝ)
    (hp : Measurable p) (hp0 : ∀ z,0≤p z)
    (hqt : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ))
    (hf : ∀ᵐ t ∂volume.restrict (Ioc 0 T),Integrable (fun x=>a (t,x)*p (t,x)))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (fun t=>scalarResolventTestSource q a φ t)=ᵐ[volume.restrict (Ioc 0 T)]
      (fun t=>∫ x,scalarResolventTimeField (fun y=>a (t,y)*p (t,y)) x*φ x) := by
  filter_upwards [hqt,hf] with t hqt hf
  exact scalarResolventTestSource_eq_density_field q a p t
    (hp.comp (measurable_const.prodMk measurable_id)) (fun x=>hp0 (t,x)) hf hqt φ hφ hk

/-- The density-tested resolvent PDE is derived from the law's temporal
tests, with density and L1 flux identification only almost everywhere in
time. The L2 time field is proved from the actual L2 density flux. -/
theorem scalar_density_resolvent_evolution_ae
    (q : ℝ → ProbabilityMeasure ℝ) (a p : ℝ × ℝ → ℝ) (T : ℝ) (hT : 0≤T)
    (ha : Measurable a) (hp : Measurable p) (hp0 : ∀ z,0≤p z)
    (hqt : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ))
    (hf : ∀ᵐ t ∂volume.restrict (Ioc 0 T),Integrable (fun x=>a (t,x)*p (t,x)))
    (hf2 : MemLp (fun z=>a z*p z) 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (heq : HasScalarResolventTemporalTests q a T) :
    HasScalarDensityResolventEvolution q a p T := by
  refine ⟨scalarResolventTimeField_spacetime_memLp_two _ _ (ha.mul hp) hf hf2,?_⟩
  intro φ hφ hk
  have hsource := scalar_resolvent_source_density_ae q a p T hp hp0 hqt hf φ hφ hk
  constructor
  · apply ((heq φ hφ hk).1).congr_ae
    simpa only [uIoc_of_le hT] using hsource
  · intro t ht
    rw [(heq φ hφ hk).2.1 t ht]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have hsource' := (ae_restrict_iff' measurableSet_Ioc).mp hsource
    filter_upwards [hsource'] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    exact hs ⟨hst.1,hst.2.trans ht.2⟩

end
end LSV
