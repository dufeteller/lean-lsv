import LSV.ClassicalScalarTimeAveraging

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarDensity
variable {d : SmoothPeriodicScalarInput} (g : ClassicalPeriodicScalarDensity d)

/-- The density viewed as a probability on the physical cell. In contrast
to the circle, this is a measure on R and can be compared as periods grow. -/
def rectangleLaw (t : ℝ) (ht : t∈Icc 0 d.T) : ProbabilityMeasure ℝ :=
  ⟨(volume.restrict (Icc 0 d.L)).withDensity (fun x => ENNReal.ofReal (g.jet 0 (t,x))),
    withDensity_probability _ _
      ((g.continuous 0).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
      (ae_of_all _ (fun x => (g.positive t ht x).le)) (g.mass t ht)⟩

/-- The circle law and the rectangle density are not independently chosen. -/
theorem rectangleLaw_circle (t : ℝ) (ht : t∈Icc 0 d.T) :
    Measure.map (fun x : ℝ => ((x/d.L : ℝ) : UnitAddCircle))
      (g.rectangleLaw t ht : Measure ℝ)=(d.weakLaw t : Measure UnitAddCircle) := g.law t ht

theorem rectangleLaw_integral (t : ℝ) (ht : t∈Icc 0 d.T) (f : ℝ → ℝ) :
    (∫ x, f x ∂(g.rectangleLaw t ht : Measure ℝ))=
      ∫ x in Icc 0 d.L, g.jet 0 (t,x)*f x :=
  integral_withDensity_ofReal _ _
    ((g.continuous 0).comp (continuous_const.prodMk continuous_id)).aemeasurable
    (ae_of_all _ (fun x => (g.positive t ht x).le)) f

/-- Recenter the actual scalar probability on the whole line. This does not
yet claim convergence to a whole-line diffusion. -/
def centeredLaw (t : ℝ) (ht : t∈Icc 0 d.T) : ProbabilityMeasure ℝ :=
  (g.rectangleLaw t ht).map (fun x => x-d.L/2)

theorem centeredLaw_integral (t : ℝ) (ht : t∈Icc 0 d.T)
    (f : ℝ → ℝ) (hf : StronglyMeasurable f) :
    (∫ x, f x ∂(g.centeredLaw t ht : Measure ℝ))=
      ∫ x in Icc 0 d.L, g.jet 0 (t,x)*f (x-d.L/2) := by
  change (∫ x, f x ∂Measure.map (fun x => x-d.L/2) (g.rectangleLaw t ht : Measure ℝ))=_
  have hm : Measurable (fun x : ℝ => x-d.L/2) := measurable_id.sub_const _
  rw [integral_map_of_stronglyMeasurable hm hf]
  exact g.rectangleLaw_integral t ht _

theorem circle_moment (h : C(UnitAddCircle,ℝ)) (t : ℝ) (ht : t∈Icc 0 d.T) :
    d.weakMoment h t=∫ x in Icc 0 d.L, g.jet 0 (t,x)*h ((x/d.L : ℝ) : UnitAddCircle) := by
  unfold SmoothPeriodicScalarInput.weakMoment
  have hm : Continuous (fun x : ℝ => ((x/d.L : ℝ) : UnitAddCircle)) :=
    continuous_quotient_mk'.comp (continuous_id.div_const d.L)
  rw [← g.rectangleLaw_circle t ht,
    integral_map_of_stronglyMeasurable hm.measurable h.continuous.stronglyMeasurable]
  exact g.rectangleLaw_integral t ht _

/-- Periodic tests descend to the circle without making its Borel
representative continuous. -/
def circleTest (_g : ClassicalPeriodicScalarDensity d)
    (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f d.L) :
    C(UnitAddCircle,ℝ) :=
  ⟨fun z => scalarCircleField d.L (fun tx => f tx.2) (fun _ => hp) (0,z),
    (scalarCircleField_continuous d.L _ (hf.comp continuous_snd) (fun _ => hp)).comp
      (continuous_const.prodMk continuous_id)⟩

theorem circleTest_coe (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f d.L) (x : ℝ) :
    g.circleTest f hf hp ((x/d.L : ℝ) : UnitAddCircle)=f x :=
  scalarCircleField_coe d.L d.hL (fun tx => f tx.2) (fun _ => hp) 0 x

theorem moment_time_bound (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f d.L)
    (amax C₁ C₂ : ℝ) (ha : ∀ z, d.a z≤amax)
    (h₁ : ∀ x, |deriv f x|≤C₁) (h₂ : ∀ x, |deriv (deriv f) x|≤C₂)
    (s t : ℝ) (hs : s∈Icc 0 d.T) (ht : t∈Icc 0 d.T) :
    |(∫ x in Icc 0 d.L, g.jet 0 (t,x)*f x)-
      (∫ x in Icc 0 d.L, g.jet 0 (s,x)*f x)|≤amax/2*(C₂+C₁)*|t-s| := by
  let h := g.circleTest f hf.continuous hp
  have he : (fun x : ℝ => h ((x/d.L : ℝ) : UnitAddCircle))=f :=
    funext (g.circleTest_coe f hf.continuous hp)
  have hsm : ContDiff ℝ ∞ (fun x : ℝ => h ((x/d.L : ℝ) : UnitAddCircle)) := by rwa [he]
  have h₁' : ∀ x, |deriv (fun x : ℝ => h ((x/d.L : ℝ) : UnitAddCircle)) x|≤C₁ := by rwa [he]
  have h₂' : ∀ x, |deriv (deriv (fun x : ℝ => h ((x/d.L : ℝ) : UnitAddCircle))) x|≤C₂ := by rwa [he]
  have hb := d.weakMoment_time_bound h hsm amax C₁ C₂ ha h₁' h₂' s t hs ht
  rw [g.circle_moment h t ht,g.circle_moment h s hs] at hb
  simpa only [show ∀ x, h ((x/d.L : ℝ) : UnitAddCircle)=f x from congrFun he] using hb

/-- The classical density satisfies exactly the weak equation of the
constructed law, with its original datum. Occupation equality transfers
both terms; no new weak PDE assumption is introduced. -/
theorem weak_equation (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hp : Function.Periodic χ d.L)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) (hβ' : Continuous β')
    (hd : ∀ t, HasDerivAt β (β' t) t) (hT : β d.T=0) :
    (∫ tx, g.jet 0 tx*(β' tx.1*χ tx.2) ∂activePriceMeasure d.T d.L)+
      (∫ tx, g.jet 0 tx*(β tx.1*(d.a tx/2*(deriv (deriv χ) tx.2-deriv χ tx.2)))
        ∂activePriceMeasure d.T d.L)+
      β 0*(∫ x in Icc 0 d.L, d.r x*χ x)=0 := by
  have hm : activePriceMeasure d.T d.L=d.scalarOccupationBase := by
    unfold activePriceMeasure activeTimeMeasure SmoothPeriodicScalarInput.scalarOccupationBase compactTimeMeasure
    rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))]
  have hq : g.jet 0=ᵐ[activePriceMeasure d.T d.L] d.weakDensity := by rw [hm]; exact g.occupation
  have he (F : ℝ × ℝ → ℝ) :
      (∫ tx, g.jet 0 tx*F tx ∂activePriceMeasure d.T d.L)=
        ∫ tx, d.weakDensity tx*F tx ∂activePriceMeasure d.T d.L :=
    integral_congr_ae (hq.mono (fun tx hx => congrArg (fun u => u*F tx) hx))
  rw [he,he]
  exact d.weakDensity_equation χ hχ hp β β' K hβ hβ' hd hT

end ClassicalPeriodicScalarDensity
end
end LSV
