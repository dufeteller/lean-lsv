import LSV.ScalarPeriodicSmoothing

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Narrow continuity also allows a continuously varying test on a compact
space. Uniform convergence of the tests, not pointwise convergence, is used. -/
theorem continuous_circle_probability_pairing {X : Type*} [TopologicalSpace X]
    (ν : X → ProbabilityMeasure UnitAddCircle) (hν : Continuous ν)
    (F : X → C(UnitAddCircle,ℝ)) (hF : Continuous F) :
    Continuous (fun t => ∫ z, F t z ∂(ν t : Measure UnitAddCircle)) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  have hi (t u : X) : Integrable (F u) (ν t : Measure UnitAddCircle) :=
    (F u).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (t : X) :
      ‖(∫ z, F t z ∂(ν t : Measure UnitAddCircle))-
        (∫ z, F t₀ z ∂(ν t : Measure UnitAddCircle))‖≤‖F t-F t₀‖ := by
    rw [← integral_sub (hi t t) (hi t t₀)]
    simpa using norm_integral_le_of_norm_le_const
      (μ := (ν t : Measure UnitAddCircle))
      (f := fun z => F t z-F t₀ z)
      (ae_of_all _ (fun z => (F t-F t₀).norm_coe_le_norm z))
  have hr : Tendsto (fun t => (∫ z, F t z ∂(ν t : Measure UnitAddCircle))-
      (∫ z, F t₀ z ∂(ν t : Measure UnitAddCircle))) (𝓝 t₀) (𝓝 0) := by
    apply squeeze_zero_norm hb
    simpa using ((hF.continuousAt (x := t₀)).sub_const (F t₀)).norm
  have hc := ((ProbabilityMeasure.continuous_integral_continuousMap (F t₀)).comp hν).continuousAt (x := t₀)
  simpa only [ContinuousAt,Function.comp_def,sub_add_cancel,zero_add] using hr.add hc

/-- Descend a jointly continuous time-dependent physical field. The
representative at the join is not itself a continuous function. -/
def scalarCircleField (L : ℝ) (F : ℝ × ℝ → ℝ)
    (hp : ∀ t, Function.Periodic (fun y => F (t,y)) L) : ℝ × UnitAddCircle → ℝ :=
  fun w => (show Function.Periodic (fun y => F (w.1,L*y)) 1 from by
    intro y
    change F (w.1,L*(y+1))=F (w.1,L*y)
    rw [mul_add,mul_one]; exact hp w.1 (L*y)).lift w.2

theorem scalarCircleField_continuous (L : ℝ) (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hp : ∀ t, Function.Periodic (fun y => F (t,y)) L) :
    Continuous (scalarCircleField L F hp) := by
  have hq : IsOpenQuotientMap (fun y : ℝ => (y : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  apply (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.mp
  exact hF.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))

theorem scalarCircleField_rep (L : ℝ) (F : ℝ × ℝ → ℝ)
    (hp : ∀ t, Function.Periodic (fun y => F (t,y)) L) (w : ℝ × UnitAddCircle) :
    scalarCircleField L F hp w=F (w.1,L*(AddCircle.equivIco (1:ℝ) 0 w.2 : ℝ)) := by
  conv_lhs => rw [show w=(w.1,(((AddCircle.equivIco (1:ℝ) 0 w.2 : ℝ) : UnitAddCircle))) by
    rw [AddCircle.coe_equivIco]]
  rfl

theorem scalarCircleField_coe (L : ℝ) (hL : 0<L) (F : ℝ × ℝ → ℝ)
    (hp : ∀ t, Function.Periodic (fun y => F (t,y)) L) (t y : ℝ) :
    scalarCircleField L F hp (t,((y/L : ℝ) : UnitAddCircle))=F (t,y) := by
  change F (t,L*(y/L))=_
  rw [mul_div_cancel₀ y hL.ne']

namespace SmoothPeriodicScalarInput

/-- The generator paired with the SAME constructed scalar law is continuous.
Only the primitive smooth coefficient and the test are differentiated. -/
theorem weakGeneratorMoment_continuous (d : SmoothPeriodicScalarInput)
    (h : C(UnitAddCircle,ℝ))
    (hs : ContDiff ℝ ∞ (fun y : ℝ => h ((y/d.L : ℝ) : UnitAddCircle))) :
    Continuous (d.weakGeneratorMoment h) := by
  let χ : ScalarPeriodicKernel d.L := {
    value := fun y => h ((y/d.L : ℝ) : UnitAddCircle)
    smooth := hs
    periodic := by
      intro y
      dsimp
      congr 1
      rw [add_div,div_self d.hL.ne']
      simp }
  let F : ℝ × ℝ → ℝ := fun ty =>
    d.a ty/2*(χ.derivative.derivative.value ty.2-χ.derivative.value ty.2)
  have hF : Continuous F := (d.smooth_a.continuous.div_const 2).mul
    ((χ.derivative.derivative.smooth.continuous.comp continuous_snd).sub
      (χ.derivative.smooth.continuous.comp continuous_snd))
  have hp : ∀ t, Function.Periodic (fun y => F (t,y)) d.L := by
    intro t y
    change d.a (t,y+d.L)/2*(χ.derivative.derivative.value (y+d.L)-χ.derivative.value (y+d.L))=_
    rw [show d.a (t,y+d.L)=d.a (t,y) from d.periodic_a t y,
      χ.derivative.derivative.periodic,χ.derivative.periodic]
  let f : ℝ → C(UnitAddCircle,ℝ) := fun t =>
    ⟨fun z => scalarCircleField d.L F hp (t,z),
      (scalarCircleField_continuous d.L F hF hp).comp (continuous_const.prodMk continuous_id)⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f
    (scalarCircleField_continuous d.L F hF hp)
  have hc := continuous_circle_probability_pairing d.weakLaw d.weakLaw_continuous f hf
  have he : (fun t => ∫ z, f t z ∂(d.weakLaw t : Measure UnitAddCircle))=
      d.weakGeneratorMoment h := by
    funext t
    apply integral_congr_ae
    exact ae_of_all _ (fun z => scalarCircleField_rep d.L F hp (t,z))
  rwa [he] at hc

/-- Classical time differentiation of every smooth tested moment, obtained
from the weak equation. This does not assume classical regularity of q. -/
theorem weakMoment_hasDerivAt (d : SmoothPeriodicScalarInput)
    (h : C(UnitAddCircle,ℝ))
    (hs : ContDiff ℝ ∞ (fun y : ℝ => h ((y/d.L : ℝ) : UnitAddCircle)))
    (t : ℝ) (ht : t∈Ioo 0 d.T) :
    HasDerivAt (d.weakMoment h) (d.weakGeneratorMoment h t) t := by
  have hc := d.weakGeneratorMoment_continuous h hs
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).const_add
      (∫ y in Icc 0 d.L, d.r y*h ((y/d.L : ℝ) : UnitAddCircle))
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact d.weakMoment_initial_evolution h hs u ⟨hu.1.le,hu.2.le⟩

end SmoothPeriodicScalarInput
end
end LSV
