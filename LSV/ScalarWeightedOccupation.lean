import LSV.ScalarSmoothedOccupationL2
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- Disintegration of the actual occupation identity for a time-dependent
Borel test. Integrability is the only additional condition on the test; the
law and density are the same previously constructed objects. -/
theorem scalar_timeDependent_occupation (d : SmoothPeriodicScalarInput)
    (F : ℝ × UnitAddCircle → ℝ) (hF : Measurable F)
    (hi : Integrable (fun ty => d.weakDensity ty*F (d.scalarCirclePoint ty))
      d.scalarOccupationBase) :
    (fun t => ∫ z, F (t,z) ∂(d.weakLaw t : Measure UnitAddCircle)) =ᵐ[compactTimeMeasure d.T]
      (fun t => ∫ y in Icc 0 d.L, d.weakDensity (t,y)*F (d.scalarCirclePoint (t,y))) := by
  have hl := (d.scalar_occupation_integrable_iff F hF).mpr hi
  have hn := (Measure.integrable_compProd_iff hl.aestronglyMeasurable).mp hl
  have hm : StronglyMeasurable (fun t => ∫ z, F (t,z) ∂(d.weakLaw t : Measure UnitAddCircle)) :=
    hF.stronglyMeasurable.integral_kernel_prod_right'
      (κ := narrowContinuousKernel d.weakLaw d.weakLaw_continuous)
  have hli : Integrable (fun t => ∫ z, F (t,z) ∂(d.weakLaw t : Measure UnitAddCircle))
      (compactTimeMeasure d.T) := hn.2.mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun t => norm_integral_le_integral_norm _))
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hli.integrableOn) (fun _ _ _ => hi.integral_prod_left.integrableOn)
  intro s hs _
  let Fs : ℝ × UnitAddCircle → ℝ := (Prod.fst ⁻¹' s).indicator F
  have hFs : Measurable Fs := hF.indicator (hs.preimage measurable_fst)
  have his : Integrable (fun ty => d.weakDensity ty*Fs (d.scalarCirclePoint ty))
      d.scalarOccupationBase := by
    have h := hi.indicator (hs.preimage measurable_fst)
    convert h using 1
    funext ty
    by_cases ht : ty.1∈s <;> simp [Fs,scalarCirclePoint,ht]
  have he := d.scalar_timeLaw_integral_transfer Fs hFs his
  unfold scalarOccupationBase at he
  rw [integral_prod _ his] at he
  have heL : (fun t => ∫ z, Fs (t,z) ∂(d.weakLaw t : Measure UnitAddCircle))=
      s.indicator (fun t => ∫ z, F (t,z) ∂(d.weakLaw t : Measure UnitAddCircle)) := by
    funext t
    by_cases ht : t∈s <;> simp [Fs,ht]
  have heR : (fun t => ∫ y in Icc 0 d.L, d.weakDensity (t,y)*Fs (d.scalarCirclePoint (t,y)))=
      s.indicator (fun t => ∫ y in Icc 0 d.L,
        d.weakDensity (t,y)*F (d.scalarCirclePoint (t,y))) := by
    funext t
    by_cases ht : t∈s <;> simp [Fs,scalarCirclePoint,ht]
  rw [heL,heR,integral_indicator hs,integral_indicator hs] at he
  exact he

/-- The regularized forward flux is a convolution of a*q, including when a
depends on time. This is not inferred from fixed-test identities by taking an
uncountable intersection of exceptional sets. -/
theorem smoothedFlux_occupation (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (x : ℝ) :
    (fun t => d.smoothedFlux K t x) =ᵐ[compactTimeMeasure d.T]
      (fun t => ∫ y in Icc 0 d.L, d.a (t,y)*d.weakDensity (t,y)*K.value (x-y)) := by
  let F : ℝ × UnitAddCircle → ℝ := fun tz => d.circleCoefficient tz.1 tz.2*K.circleTest x tz.2
  have hF : Continuous F := (scalarCircleField_continuous d.L d.a
    d.smooth_a.continuous d.periodic_a).mul ((K.circleTest x).continuous.comp continuous_snd)
  have heF (ty : ℝ × ℝ) : F (d.scalarCirclePoint ty)=d.a ty*K.value (x-ty.2) := by
    dsimp [F,scalarCirclePoint,circleCoefficient]
    rw [scalarCircleField_coe d.L d.hL d.a d.periodic_a,K.circleTest_coe d.hL]
  have hi : Integrable (fun ty => d.weakDensity ty*F (d.scalarCirclePoint ty))
      d.scalarOccupationBase := by
    simp_rw [heF]
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((d.smooth_a.continuous).mul (K.smooth.continuous.comp
        (continuous_const.sub continuous_snd))).continuousOn
    exact d.weakDensity_compact_integrable.mul_bdd
      ((d.smooth_a.continuous).mul (K.smooth.continuous.comp
        (continuous_const.sub continuous_snd))).aestronglyMeasurable
      (((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))).mono
          (fun ty ht => hC ty ht))
  have he := d.scalar_timeDependent_occupation F hF.measurable hi
  filter_upwards [he] with t ht
  change (∫ z, F (t,z) ∂(d.weakLaw t : Measure UnitAddCircle))=_
  rw [ht]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by dsimp only; rw [heF]; ring)

theorem smoothedFlux_occupation_sections (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) :
    ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ x ∂volume.restrict (Icc 0 d.L),
      d.smoothedFlux K t x=∫ y in Icc 0 d.L, d.a (t,y)*d.weakDensity (t,y)*K.value (x-y) := by
  have hq := d.weakDensity_stronglyMeasurable.comp_measurable
    (show Measurable (fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.2)) by fun_prop)
  have ha : StronglyMeasurable (fun w : (ℝ × ℝ) × ℝ => d.a (w.1.1,w.2)) :=
    (d.smooth_a.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).stronglyMeasurable
  have hK : StronglyMeasurable (fun w : (ℝ × ℝ) × ℝ => K.value (w.1.2-w.2)) :=
    (K.smooth.continuous.comp (continuous_fst.snd.sub continuous_snd)).stronglyMeasurable
  have hm : MeasurableSet {tx : ℝ × ℝ | d.smoothedFlux K tx.1 tx.2=
      ∫ y in Icc 0 d.L, d.a (tx.1,y)*d.weakDensity (tx.1,y)*K.value (tx.2-y)} :=
    measurableSet_eq_fun (d.smoothedFlux_joint_continuous K).measurable
      (((ha.mul hq).mul hK).integral_prod_right').measurable
  exact (Measure.ae_ae_comm hm).mpr (ae_of_all _ (fun x => d.smoothedFlux_occupation K x))

end SmoothPeriodicScalarInput
end
end LSV
