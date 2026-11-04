import LSV.ScalarConstructedOccupation

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

def weakMoment (d : SmoothPeriodicScalarInput) (h : C(UnitAddCircle,ℝ)) (t : ℝ) : ℝ :=
  ∫ z, h z ∂(d.weakLaw t : Measure UnitAddCircle)

def weakGeneratorMoment (d : SmoothPeriodicScalarInput) (h : C(UnitAddCircle,ℝ)) (t : ℝ) : ℝ :=
  ∫ z, d.generator (fun y => h ((y/d.L : ℝ) : UnitAddCircle)) (t,z)
    ∂(d.weakLaw t : Measure UnitAddCircle)

def liftedCircleTest (h : C(UnitAddCircle,ℝ)) : C(UnitAddTorus (Fin 2),ℝ) :=
  ⟨fun z => h (z 1),h.continuous.comp (continuous_apply 1)⟩

theorem weakMoment_as_actual (d : SmoothPeriodicScalarInput) (h : C(UnitAddCircle,ℝ)) :
    d.weakMoment h=d.selectedSequence.actualLawMoment d.auxiliaryProfile d.selectedLimit (liftedCircleTest h) := by
  funext t
  exact d.selectedSequence.torusFactorLaw_integral d.auxiliaryProfile d.selectedLimit t h h.continuous.measurable

theorem weakGeneratorMoment_as_actual (d : SmoothPeriodicScalarInput) (h : C(UnitAddCircle,ℝ))
    (hs : ContDiff ℝ ∞ (fun y : ℝ => h ((y/d.L : ℝ) : UnitAddCircle))) :
    d.weakGeneratorMoment h=d.selectedSequence.actualLawGeneratorMoment d.auxiliaryProfile d.selectedLimit
      (fun z => h ((z.2/d.L : ℝ) : UnitAddCircle)) := by
  funext t
  have hm := SelectedFiniteDensitySequence.scalarFactorGenerator_measurable d.auxiliaryProfile _ hs
  have he := d.selectedSequence.torusFactorLaw_integral d.auxiliaryProfile d.selectedLimit t
    (fun z => SelectedFiniteDensitySequence.scalarFactorGenerator d.auxiliaryCurve
      (fun y => h ((y/d.L : ℝ) : UnitAddCircle)) (t,z))
    (hm.comp (measurable_const.prodMk measurable_id))
  simp_rw [d.auxiliary_generator] at he
  refine he.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ (fun z => (d.auxiliary_generator _ (t,z 1)).symm.trans
    (d.selectedSequence.torusGenerator_factor_closure d.selectedLimit _ hs (t,z)).symm)

theorem weakGeneratorMoment_integrable (d : SmoothPeriodicScalarInput) (h : C(UnitAddCircle,ℝ))
    (hs : ContDiff ℝ ∞ (fun y : ℝ => h ((y/d.L : ℝ) : UnitAddCircle))) :
    Integrable (d.weakGeneratorMoment h) (compactTimeMeasure d.T) := by
  rw [d.weakGeneratorMoment_as_actual h hs]
  exact d.selectedSequence.actualLawGeneratorMoment_integrable d.auxiliaryProfile d.selectedLimit _
    (hs.comp contDiff_snd)

/-- Evolution at every time, including the two endpoints and the exact
primitive initial density. No time differentiability of the density is assumed. -/
theorem weakMoment_initial_evolution (d : SmoothPeriodicScalarInput) (h : C(UnitAddCircle,ℝ))
    (hs : ContDiff ℝ ∞ (fun y : ℝ => h ((y/d.L : ℝ) : UnitAddCircle)))
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    d.weakMoment h t=(∫ y in Icc 0 d.L, d.r y*h ((y/d.L : ℝ) : UnitAddCircle))+
      ∫ s in 0..t, d.weakGeneratorMoment h s := by
  have he := d.selectedSequence.actualLawMoment_initial_evolution d.auxiliaryProfile d.selectedLimit
    (liftedCircleTest h) (hs.comp contDiff_snd) t ht
  rw [← d.weakMoment_as_actual h] at he
  change d.weakMoment h t-d.weakMoment h 0=∫ x in 0..t,
    d.selectedSequence.actualLawGeneratorMoment d.auxiliaryProfile d.selectedLimit
      (fun z => h ((z.2/d.L : ℝ) : UnitAddCircle)) x at he
  rw [← d.weakGeneratorMoment_as_actual h hs] at he
  have hi : d.weakMoment h 0=∫ y in Icc 0 d.L, d.r y*h ((y/d.L : ℝ) : UnitAddCircle) := d.weakLaw_initial h
  rw [hi] at he
  linarith

theorem weakMoment_absolutelyContinuous (d : SmoothPeriodicScalarInput) (h : C(UnitAddCircle,ℝ))
    (hs : ContDiff ℝ ∞ (fun y : ℝ => h ((y/d.L : ℝ) : UnitAddCircle))) :
    AbsolutelyContinuousOnInterval (d.weakMoment h) 0 d.T := by
  rw [d.weakMoment_as_actual h]
  exact d.selectedSequence.actualLawMoment_absolutelyContinuous_closed d.auxiliaryProfile
    d.selectedLimit (liftedCircleTest h) (hs.comp contDiff_snd)

/-- A generator bound involving only the upper variance and physical test
derivatives. In particular it has no minimum-density or score constant. -/
theorem weakGeneratorMoment_bound (d : SmoothPeriodicScalarInput)
    (h : C(UnitAddCircle,ℝ)) (amax C₁ C₂ : ℝ) (ha : ∀ z, d.a z≤amax)
    (h₁ : ∀ y, |deriv (fun y => h ((y/d.L : ℝ) : UnitAddCircle)) y|≤C₁)
    (h₂ : ∀ y, |deriv (deriv (fun y => h ((y/d.L : ℝ) : UnitAddCircle))) y|≤C₂) (t : ℝ) :
    |d.weakGeneratorMoment h t|≤amax/2*(C₂+C₁) := by
  have ha0 : 0≤amax := (d.positive_a (0,0)).le.trans (ha (0,0))
  have hC₁ : 0≤C₁ := (abs_nonneg _).trans (h₁ 0)
  have hC₂ : 0≤C₂ := (abs_nonneg _).trans (h₂ 0)
  have hb (z : UnitAddCircle) : |d.generator (fun y => h ((y/d.L : ℝ) : UnitAddCircle)) (t,z)|≤amax/2*(C₂+C₁) := by
    dsimp [generator]
    rw [abs_mul,abs_of_pos (div_pos (d.positive_a _) (by norm_num))]
    apply mul_le_mul (div_le_div_of_nonneg_right (ha _) (by norm_num))
      ((abs_sub _ _).trans (add_le_add (h₂ _) (h₁ _))) (abs_nonneg _) (by positivity)
  have hh := norm_integral_le_of_norm_le_const
    (μ := (d.weakLaw t : Measure UnitAddCircle))
    (f := fun z => d.generator (fun y => h ((y/d.L : ℝ) : UnitAddCircle)) (t,z))
    (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using hb z))
  simpa [weakGeneratorMoment,Real.norm_eq_abs] using hh

/-- Uniform weak temporal modulus on the closed time interval. The constant
does not depend on the initial density or on any spatial derivative of a. -/
theorem weakMoment_time_bound (d : SmoothPeriodicScalarInput)
    (h : C(UnitAddCircle,ℝ))
    (hs : ContDiff ℝ ∞ (fun y : ℝ => h ((y/d.L : ℝ) : UnitAddCircle)))
    (amax C₁ C₂ : ℝ) (ha : ∀ z, d.a z≤amax)
    (h₁ : ∀ y, |deriv (fun y => h ((y/d.L : ℝ) : UnitAddCircle)) y|≤C₁)
    (h₂ : ∀ y, |deriv (deriv (fun y => h ((y/d.L : ℝ) : UnitAddCircle))) y|≤C₂)
    (s t : ℝ) (hsI : s∈Icc 0 d.T) (htI : t∈Icc 0 d.T) :
    |d.weakMoment h t-d.weakMoment h s|≤amax/2*(C₂+C₁)*|t-s| := by
  have hi : IntegrableOn (d.weakGeneratorMoment h) (Icc 0 d.T) volume := d.weakGeneratorMoment_integrable h hs
  have hint (u : ℝ) (hu : u∈Icc 0 d.T) : IntervalIntegrable (d.weakGeneratorMoment h) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
      (hi.mono_set (fun x hx => ⟨hx.1,hx.2.trans hu.2⟩))
  have he : d.weakMoment h t-d.weakMoment h s=∫ x in s..t, d.weakGeneratorMoment h x := by
    rw [d.weakMoment_initial_evolution h hs t htI,d.weakMoment_initial_evolution h hs s hsI]
    simp only [add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (hint t htI) (hint s hsI)
  rw [he]
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (f := d.weakGeneratorMoment h)
      (fun x _ => by simpa only [Real.norm_eq_abs] using d.weakGeneratorMoment_bound h amax C₁ C₂ ha h₁ h₂ x)
      (a := s) (b := t))

/-- The equation for the selected law, rather than an existentially unrelated
scalar solution. This connects the weak equation to all preceding properties. -/
theorem weakLaw_equation (d : SmoothPeriodicScalarInput) (h : C(UnitAddCircle,ℝ))
    (hs : ContDiff ℝ ∞ (fun y : ℝ => h ((y/d.L : ℝ) : UnitAddCircle)))
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) (hβ' : Continuous β')
    (hd : ∀ t, HasDerivAt β (β' t) t) (hT : β d.T=0) :
    (∫ t, β' t*d.weakMoment h t ∂compactTimeMeasure d.T)+
      (∫ t, β t*d.weakGeneratorMoment h t ∂compactTimeMeasure d.T)+
      β 0*(∫ y in Icc 0 d.L, d.r y*h ((y/d.L : ℝ) : UnitAddCircle))=0 := by
  have he := d.selectedSequence.actual_factor_law_weak_equation d.auxiliaryProfile
    d.selectedLimit h hs β β' K hβ hβ' hd hT
  simp_rw [d.auxiliary_generator,integral_const_mul] at he
  change (∫ t, β' t*d.weakMoment h t ∂compactTimeMeasure d.T)+
    (∫ t, β t*d.weakGeneratorMoment h t ∂compactTimeMeasure d.T)+
    β 0*(∫ z, h z ∂(d.weakLaw 0 : Measure UnitAddCircle))=0 at he
  rwa [d.weakLaw_initial h] at he

end SmoothPeriodicScalarInput
end
end LSV
