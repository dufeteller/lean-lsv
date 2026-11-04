import LSV.TorusOccupationIdentity
import LSV.Classical.TorusOccupationMeasures

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
open scoped ENNReal
open ProbabilityTheory
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Fubini for the actual occupation measure of the constructed law curve. -/
theorem lawOccupation_tensor_integral (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (f : ℝ →ᵇ ℝ) (h : UnitAddTorus (Fin 2) →ᵇ ℝ) :
    (∫ w, f w.1*h w.2 ∂S.lawOccupation hg L)=
      ∫ t, f t*(∫ z, h z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))) ∂compactTimeMeasure g.T := by
  have hi : Integrable (fun w : ℝ × UnitAddTorus (Fin 2) => f w.1*h w.2) (S.lawOccupation hg L) :=
    (boundedTensor f h).integrable _
  have hh := Measure.integral_compProd hi
  change (∫ w, f w.1*h w.2 ∂S.lawOccupation hg L)=_
  refine hh.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ (fun t => integral_const_mul (f t) _)

/-- The mapped Lebesgue density has the corresponding tensor moments,
with all weighted integrability proved from the genuine L1 density. -/
theorem densityTorusOccupation_tensor_integral (L : S.StrongDensityLimit)
    (f : ℝ →ᵇ ℝ) (h : UnitAddTorus (Fin 2) →ᵇ ℝ) :
    (∫ w, f w.1*h w.2 ∂S.densityTorusOccupation L)=
      ∫ t, f t*(∫ z, h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)*L.density (t,z)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly) ∂compactTimeMeasure g.T := by
  let H := boundedTensor f h
  have hmap := S.jointTorusPoint_continuous.measurable
  have hInt := integral_map_of_stronglyMeasurable (μ := S.densityOccupation L) hmap H.continuous.stronglyMeasurable
  have hp : AEMeasurable (fun w => L.density w) S.occupationBase :=
    ((L1.integrable_coeFn L.density).mono_measure S.occupationBase_le).aestronglyMeasurable.aemeasurable
  have hpos := L.nonnegative.filter_mono (ae_mono S.occupationBase_le)
  have hw := integral_withDensity_ofReal S.occupationBase L.density hp hpos (fun w => H (S.jointTorusPoint w))
  have hi := (L1.integrable_coeFn L.density).mono_measure S.occupationBase_le
  let J := H.compContinuous ⟨S.jointTorusPoint,S.jointTorusPoint_continuous⟩
  have hij : Integrable (fun w => L.density w*J w) S.occupationBase :=
    hi.mul_bdd J.continuous.aestronglyMeasurable (ae_of_all _ (fun w => J.norm_coe_le_norm w))
  have hfub := integral_prod (fun w => L.density w*J w) hij
  refine hInt.trans (hw.trans (hfub.trans ?_))
  apply integral_congr_ae
  filter_upwards [] with t
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by change L.density (t,z)*(f t*h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) = f t*(h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)*L.density (t,z)); ring)

/-- Equality of actual measures on time x torus. This closes the gap from
separate testwise a.e. identities; no simultaneous exceptional set for an
uncountable family is assumed. Finite-measure tensor uniqueness supplies it. -/
theorem torus_occupation_measure_eq (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    S.lawOccupation hg L=S.densityTorusOccupation L := by
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro f h
  rw [S.lawOccupation_tensor_integral hg L f h,S.densityTorusOccupation_tensor_integral L f h]
  apply integral_congr_ae
  filter_upwards [S.torusLawReal_occupation_moments hg L h.toContinuousMap] with t ht
  exact congrArg (fun x : ℝ => f t*x) ht
end ClassicalSelectedFiniteDensitySequence
end
end LSV
