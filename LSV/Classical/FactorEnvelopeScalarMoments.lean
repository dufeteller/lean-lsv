import LSV.FactorEnvelopeScalarMoments
import LSV.Classical.FactorEnvelopeTimewise

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Finite moments of the SAME continuous factor law give real, integrable
moments of the SAME density marginal at almost every time. -/
theorem factorLaw_finite_scalar_moment_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (U : ℝ × ℝ → ℝ) (hU : Measurable U)
    (hU0 : ∀ w, 0 ≤ U w)
    (hb : ∀ᵐ t ∂compactTimeMeasure g.T, (∫⁻ z, ENNReal.ofReal (U (t,circleFactorRepresentative g z))
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle))<⊤) :
    ∀ᵐ t ∂compactTimeMeasure g.T,
      Integrable (fun y => U (t,y)*(∫ x in Icc 0 g.initial.Lx, L.density (t,(x,y))))
        (volume.restrict (Icc 0 g.initial.Ly)) ∧
      (∫ y in Icc 0 g.initial.Ly, U (t,y)*(∫ x in Icc 0 g.initial.Lx, L.density (t,(x,y))))=
        (∫⁻ z, ENNReal.ofReal (U (t,circleFactorRepresentative g z))
          ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle)).toReal := by
  have he := S.factorLaw_physical_envelope_timewise hg L (fun w => ENNReal.ofReal (U w)) hU.ennreal_ofReal
  have hp0 := Measure.ae_ae_of_ae_prod (L.nonnegative.filter_mono (ae_mono S.occupationBase_le))
  filter_upwards [he,hp0,hb] with t ht hpt hbt
  have hh := scalar_marginal_moment_from_finite_budget
    (fun z => L.density (t,z)) (fun y => U (t,y))
    ((Lp.stronglyMeasurable L.density).measurable.comp (measurable_const.prodMk measurable_id)) hpt
    (hU.comp (measurable_const.prodMk measurable_id)) (fun y => hU0 (t,y))
    (ht.symm.trans_lt hbt)
  refine ⟨hh.1,?_⟩
  exact hh.2.trans (congrArg ENNReal.toReal ht.symm)
end ClassicalSelectedFiniteDensitySequence
end
end LSV
