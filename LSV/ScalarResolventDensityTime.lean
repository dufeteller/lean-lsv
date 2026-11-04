import LSV.ScalarResolventTimeField

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The explicit potential time field is jointly measurable for a Borel
flux. The integral is with respect to space only. -/
theorem scalarResolventTimeField_joint_measurable (f : ℝ × ℝ → ℝ)
    (hf : Measurable f) :
    Measurable (fun z : ℝ × ℝ => scalarResolventTimeField (fun y => f (z.1,y)) z.2) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      scalarResolventFeature z.2 z.1.2*f (z.1.1,z.2)) :=
    (scalarResolventFeature_measurable.comp (measurable_snd.prodMk measurable_fst.snd)).mul
      (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right'.measurable.sub hf).div_const 2

/-- The one-sided resolvent bound also holds jointly in time and space.
The measure in time may be restricted to an interval; Lebesgue measure
in space is infinite. -/
theorem scalarResolventTimeField_spacetime_memLp_two (f : ℝ × ℝ → ℝ)
    (τ : Measure ℝ) [SFinite τ] (hf : Measurable f)
    (hi : ∀ᵐ t ∂τ, Integrable (fun x => f (t,x)))
    (hf2 : MemLp f 2 (τ.prod volume)) :
    MemLp (fun z : ℝ × ℝ => scalarResolventTimeField (fun y => f (z.1,y)) z.2)
      2 (τ.prod volume) := by
  let G := fun z : ℝ × ℝ => scalarResolventAdjoint (fun y => f (z.1,y)) z.2
  have hm : Measurable G := by
    have hh : Measurable (fun z : (ℝ × ℝ) × ℝ =>
        scalarResolventFeature z.2 z.1.2*f (z.1.1,z.2)) :=
      (scalarResolventFeature_measurable.comp (measurable_snd.prodMk measurable_fst.snd)).mul
        (hf.comp (measurable_fst.fst.prodMk measurable_snd))
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  have hs := (memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2
  have hGsq : Integrable (fun z => G z^2) (τ.prod volume) := by
    apply (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hi,hs.prod_right_ae] with t hit hst
      exact (scalarResolventAdjoint_square_contraction _ hit hst).1
    · apply hs.integral_prod_left.mono'
        ((hm.pow_const 2).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
      filter_upwards [hi,hs.prod_right_ae] with t hit hst
      change ‖∫ x, ‖G (t,x)^2‖‖ ≤ ∫ x, f (t,x)^2
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (G (t,_)))]
      rw [abs_of_nonneg (integral_nonneg (fun x => sq_nonneg (G (t,x))))]
      exact (scalarResolventAdjoint_square_contraction _ hit hst).2
  have hG2 := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hGsq
  change MemLp (fun z => (G z-f z)/2) 2 (τ.prod volume)
  simpa only [div_eq_mul_inv,mul_comm,Pi.sub_apply] using (hG2.sub hf2).const_mul ((2:ℝ)⁻¹)

/-- Density identification turns the source from the law equation into
the explicit time field of the actual flux a p. -/
theorem scalarResolventTestSource_eq_density_field
    (q : ℝ → ProbabilityMeasure ℝ) (a p : ℝ × ℝ → ℝ) (t : ℝ)
    (hp : Measurable (fun x => p (t,x))) (hp0 : ∀ x, 0 ≤ p (t,x))
    (hf : Integrable (fun x => a (t,x)*p (t,x)))
    (hqt : volume.withDensity (fun x => ENNReal.ofReal (p (t,x))) = (q t : Measure ℝ))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    scalarResolventTestSource q a φ t =
      ∫ x, scalarResolventTimeField (fun y => a (t,y)*p (t,y)) x*φ x := by
  rw [scalarResolventTimeField_pairing _ φ hf hφ hk]
  unfold scalarResolventTestSource
  rw [← hqt, integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hp0)]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by dsimp only; ring)

/-- The time-integrated resolvent equation with its genuine density flux.
The value of a density at time zero is never used: the initial potential
is that of the possibly singular initial probability law. -/
theorem scalar_resolvent_density_field_equation
    (q : ℝ → ProbabilityMeasure ℝ) (a p : ℝ × ℝ → ℝ) (T : ℝ)
    (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z)
    (hqt : ∀ t ∈ Ioc 0 T,
      volume.withDensity (fun x => ENNReal.ofReal (p (t,x))) = (q t : Measure ℝ))
    (hf : ∀ t ∈ Ioc 0 T, Integrable (fun x => a (t,x)*p (t,x)))
    (heq : HasScalarResolventTemporalTests q a T)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    scalarResolventMoment q φ t = scalarResolventMoment q φ 0 +
      ∫ s in 0..t, ∫ x, scalarResolventTimeField (fun y => a (s,y)*p (s,y)) x*φ x := by
  rw [(heq φ hφ hk).2.1 t ht]
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht.1]
  exact ae_of_all _ (fun s hs => by
  exact scalarResolventTestSource_eq_density_field q a p s
    (hp.comp (measurable_const.prodMk measurable_id)) (fun x => hp0 (s,x))
    (hf s ⟨hs.1,hs.2.trans ht.2⟩) (hqt s ⟨hs.1,hs.2.trans ht.2⟩) φ hφ hk)

/-- Evolution with the explicit L2 time field of the SAME density flux.
This records tested evolution, rather than postulating a Hilbert-space
energy chain rule. -/
def HasScalarDensityResolventEvolution (q : ℝ → ProbabilityMeasure ℝ)
    (a p : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  MemLp (fun z : ℝ × ℝ => scalarResolventTimeField (fun y => a (z.1,y)*p (z.1,y)) z.2)
    2 ((volume.restrict (Ioc 0 T)).prod volume) ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    IntervalIntegrable (fun s => ∫ x,
      scalarResolventTimeField (fun y => a (s,y)*p (s,y)) x*φ x) volume 0 T ∧
    ∀ t ∈ Icc 0 T, scalarResolventMoment q φ t = scalarResolventMoment q φ 0 +
      ∫ s in 0..t, ∫ x, scalarResolventTimeField (fun y => a (s,y)*p (s,y)) x*φ x

theorem scalar_density_resolvent_evolution
    (q : ℝ → ProbabilityMeasure ℝ) (a p : ℝ × ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (ha : Measurable a) (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z)
    (hqt : ∀ t ∈ Ioc 0 T,
      volume.withDensity (fun x => ENNReal.ofReal (p (t,x))) = (q t : Measure ℝ))
    (hf : ∀ t ∈ Ioc 0 T, Integrable (fun x => a (t,x)*p (t,x)))
    (hf2 : MemLp (fun z => a z*p z) 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (heq : HasScalarResolventTemporalTests q a T) :
    HasScalarDensityResolventEvolution q a p T := by
  refine ⟨scalarResolventTimeField_spacetime_memLp_two _ _ (ha.mul hp) ?_ hf2, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hf t ht
  · intro φ hφ hk
    refine ⟨?_, scalar_resolvent_density_field_equation q a p T hp hp0 hqt hf heq φ hφ hk⟩
    apply ((heq φ hφ hk).1).congr
    rw [uIoc_of_le hT]
    intro s hs
    exact scalarResolventTestSource_eq_density_field q a p s
      (hp.comp (measurable_const.prodMk measurable_id)) (fun x => hp0 (s,x))
      (hf s hs) (hqt s hs) φ hφ hk

end
end LSV
