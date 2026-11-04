import LSV.TorusOccupationTransfer
import LSV.Classical.TorusOccupationIdentity

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
open scoped ENNReal
open ProbabilityTheory
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Arbitrary Borel tests, including unbounded coefficient/flux tests,
transfer through the proved occupation-measure identity. -/
theorem lawOccupation_integral_transfer (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (F : ℝ × UnitAddTorus (Fin 2) → ℝ) (hF : Measurable F) :
    (∫ w, F w ∂S.lawOccupation hg L)=
      ∫ w, L.density w*F (S.jointTorusPoint w) ∂S.occupationBase := by
  rw [S.torus_occupation_measure_eq hg L]
  have hm := integral_map_of_stronglyMeasurable (μ := S.densityOccupation L)
    S.jointTorusPoint_continuous.measurable hF.stronglyMeasurable
  have hp := ((L1.integrable_coeFn L.density).mono_measure S.occupationBase_le).aestronglyMeasurable.aemeasurable
  have hn := L.nonnegative.filter_mono (ae_mono S.occupationBase_le)
  exact hm.trans (integral_withDensity_ofReal S.occupationBase L.density hp hn _)

/-- The integrability needed for stochastic reconstruction is equivalent
to the ACTUAL weighted density integrability; it is not silently postulated. -/
theorem lawOccupation_integrable_iff (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (F : ℝ × UnitAddTorus (Fin 2) → ℝ) (hF : Measurable F) :
    Integrable F (S.lawOccupation hg L) ↔
      Integrable (fun w => L.density w*F (S.jointTorusPoint w)) S.occupationBase := by
  rw [S.torus_occupation_measure_eq hg L]
  have hmap := integrable_map_measure (μ := S.densityOccupation L)
    hF.stronglyMeasurable.aestronglyMeasurable S.jointTorusPoint_continuous.measurable.aemeasurable
  have hp := ((L1.integrable_coeFn L.density).mono_measure S.occupationBase_le).aestronglyMeasurable.aemeasurable
  have hn := L.nonnegative.filter_mono (ae_mono S.occupationBase_le)
  refine hmap.trans ?_
  have hw := integrable_withDensity_iff_integrable_smul₀' hp.ennreal_ofReal
    (ae_of_all S.occupationBase (fun w => ENNReal.ofReal_lt_top)) (g := F ∘ S.jointTorusPoint)
  refine hw.trans (integrable_congr ?_)
  filter_upwards [hn] with w h
  simp only [ENNReal.toReal_ofReal h,smul_eq_mul,Function.comp_apply]

/-- Genuine time integration against the constructed laws equals the
weighted occupation density integral, for every integrable Borel test. -/
theorem timeLaw_integral_transfer (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (F : ℝ × UnitAddTorus (Fin 2) → ℝ) (hF : Measurable F)
    (hi : Integrable (fun w => L.density w*F (S.jointTorusPoint w)) S.occupationBase) :
    (∫ t, ∫ z, F (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)=
      ∫ w, L.density w*F (S.jointTorusPoint w) ∂S.occupationBase := by
  have hli := (S.lawOccupation_integrable_iff hg L F hF).mpr hi
  have hfub := Measure.integral_compProd hli
  exact hfub.symm.trans (S.lawOccupation_integral_transfer hg L F hF)
end ClassicalSelectedFiniteDensitySequence
end
end LSV
