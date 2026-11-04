import LSV.AllTimeTorusMarginal
import LSV.Classical.AllTimeScalarMoments

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

def scalarRectangleMeasure (g : ClassicalPeriodicScalarCurve) (t : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 g.initial.Lx)).withDensity (fun x => ENNReal.ofReal (g.q (t,x)))

theorem scalarRectangle_probability (g : ClassicalPeriodicScalarCurve) (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    IsProbabilityMeasure (g.scalarRectangleMeasure t) := by
  apply withDensity_probability _ _
    ((g.continuous_q.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc)
    (ae_of_all _ (fun x => (g.positive_q t ht x).le))
  exact g.mass_q t ht

def scalarTorusLaw (g : ClassicalPeriodicScalarCurve) (t : Icc (0:ℝ) g.T) : ProbabilityMeasure UnitAddCircle :=
  ProbabilityMeasure.map (⟨g.scalarRectangleMeasure t,g.scalarRectangle_probability t t.property⟩ : ProbabilityMeasure ℝ)
    (fun x => ((x/g.initial.Lx : ℝ) : UnitAddCircle))

theorem scalarTorusLaw_integral (g : ClassicalPeriodicScalarCurve) (t : Icc (0:ℝ) g.T)
    (f : C(UnitAddCircle,ℝ)) :
    (∫ z, f z ∂(g.scalarTorusLaw t : Measure UnitAddCircle))=
      ∫ x in Icc 0 g.initial.Lx, f ((x/g.initial.Lx : ℝ) : UnitAddCircle)*g.q (t,x) := by
  change (∫ z, f z ∂Measure.map (fun x => ((x/g.initial.Lx : ℝ) : UnitAddCircle)) (g.scalarRectangleMeasure t))=_
  have hmap : Measurable (fun x : ℝ => ((x/g.initial.Lx : ℝ) : UnitAddCircle)) :=
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.div_const g.initial.Lx)).measurable
  refine (integral_map_of_stronglyMeasurable hmap f.continuous.stronglyMeasurable).trans ?_
  have hp : AEMeasurable (fun x : ℝ => g.q (t,x)) (volume.restrict (Icc 0 g.initial.Lx)) :=
    (g.continuous_q.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
  refine (integral_withDensity_ofReal (volume.restrict (Icc 0 g.initial.Lx))
    (fun x => g.q (t,x)) hp (ae_of_all _ (fun x => (g.positive_q t t.property x).le))
    (fun x => f ((x/g.initial.Lx : ℝ) : UnitAddCircle))).trans ?_
  apply integral_congr_ae
  exact ae_of_all _ (fun x => mul_comm _ _)
end ClassicalPeriodicScalarCurve

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The first-coordinate law agrees with the prescribed scalar diffusion
at EVERY time of the interval, as an equality of probability measures. -/
theorem torusLawReal_price_marginal (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (t : ℝ) (ht : t ∈ Icc 0 g.T) :
    ProbabilityMeasure.map (S.torusLawReal hg L t) (fun z : UnitAddTorus (Fin 2) => z 0)=
      g.scalarTorusLaw ⟨t,ht⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change (∫ z, f z ∂Measure.map (fun z : UnitAddTorus (Fin 2) => z 0)
    (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))=_
  have hmap : Measurable (fun z : UnitAddTorus (Fin 2) => z 0) := (continuous_apply 0).measurable
  refine (integral_map_of_stronglyMeasurable hmap f.continuous.stronglyMeasurable).trans ?_
  let F : C(UnitAddTorus (Fin 2),ℝ) := ⟨fun z => f (z 0),f.continuous.comp (continuous_apply 0)⟩
  have hLaw := S.torusLawReal_integral hg L t ht F
  have hχ : Continuous (fun x : ℝ => f ((x/g.initial.Lx : ℝ) : UnitAddCircle)) :=
    f.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.div_const g.initial.Lx))
  have hpχ : Function.Periodic (fun x : ℝ => f ((x/g.initial.Lx : ℝ) : UnitAddCircle)) g.initial.Lx := by
    intro x
    simp [add_div,div_self (ne_of_gt g.initial.hLx)]
  have hScalar := S.continuousMoment_scalar_all_time hg L _ hχ hpχ t ht
  have hTarget := g.scalarTorusLaw_integral ⟨t,ht⟩ f.toContinuousMap
  exact hLaw.trans (hScalar.trans hTarget.symm)
end ClassicalSelectedFiniteDensitySequence
end
end LSV
