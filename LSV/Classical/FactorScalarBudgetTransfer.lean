import LSV.FactorScalarBudgetTransfer
import LSV.Classical.ActualFactorLawWeakEquation

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Exact NONNEGATIVE moment transfer for the actual scalar factor law.
Both sides may be infinite: no assumed integrability can make it vacuous. -/
theorem factorLaw_nonnegative_budget_transfer (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (U : ℝ × UnitAddCircle → ℝ≥0∞) (hU : Measurable U) :
    (∫⁻ t, ∫⁻ z, U (t,z) ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T)=
      ∫⁻ w, ENNReal.ofReal (L.density w)*U (w.1,((w.2.2/g.initial.Ly : ℝ) : UnitAddCircle)) ∂S.occupationBase := by
  let F : ℝ × UnitAddTorus (Fin 2) → ℝ≥0∞ := fun w => U (w.1,w.2 1)
  have hF : Measurable F := hU.comp (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd))
  have hmap := Measure.lintegral_compProd (μ := compactTimeMeasure g.T)
    (κ := narrowContinuousKernel (S.torusLawReal hg L) (S.torusLawReal_continuous hg L)) hF
  have hfactor : (∫⁻ t, ∫⁻ z, U (t,z) ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T)=
      ∫⁻ t, ∫⁻ z, F (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T := by
    apply lintegral_congr
    intro t
    exact S.torusFactorLaw_lintegral hg L t _ (hU.comp (measurable_const.prodMk measurable_id))
  rw [hfactor]
  change (∫⁻ t, ∫⁻ z, F (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)=_
  have hc : (∫⁻ w, F w ∂S.lawOccupation hg L)=
      ∫⁻ t, ∫⁻ z, F (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T := hmap
  rw [← hc,S.torus_occupation_measure_eq hg L]
  rw [densityTorusOccupation,lintegral_map' hF.aemeasurable S.jointTorusPoint_continuous.measurable.aemeasurable]
  have hp : Measurable (fun w => ENNReal.ofReal (L.density w)) := (Lp.stronglyMeasurable L.density).measurable.ennreal_ofReal
  exact lintegral_withDensity_eq_lintegral_mul S.occupationBase hp
    (g := fun w => F (S.jointTorusPoint w)) (hF.comp S.jointTorusPoint_continuous.measurable)

/-- Borel physical-coordinate envelopes are transported exactly; no
periodicity of the envelope U(t,y) is required. -/
theorem factorLaw_physical_envelope_transfer (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (U : ℝ × ℝ → ℝ≥0∞) (hU : Measurable U) :
    (∫⁻ t, ∫⁻ z, U (t,circleFactorRepresentative g z)
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T)=
      ∫⁻ w, ENNReal.ofReal (L.density w)*U (w.1,w.2.2) ∂S.occupationBase := by
  have hr : Measurable (circleFactorRepresentative g) := measurable_const.mul
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable)
  have hh := S.factorLaw_nonnegative_budget_transfer hg L
    (fun w => U (w.1,circleFactorRepresentative g w.2))
    (hU.comp (measurable_fst.prodMk (hr.comp measurable_snd)))
  refine hh.trans ?_
  apply lintegral_congr_ae
  have hi : ∀ᵐ w ∂S.occupationBase, torusRectangleRepresentative g.initial.Lx g.initial.Ly
      (normalizedTorusPoint g.initial.Lx g.initial.Ly w.2)=w.2 :=
    Measure.quasiMeasurePreserving_snd.ae (torusRectangleRepresentative_inverse_ae
      g.initial.Lx g.initial.Ly g.initial.hLx g.initial.hLy)
  filter_upwards [hi] with w hw
  have hy := congrArg Prod.snd hw
  change circleFactorRepresentative g ((w.2.2/g.initial.Ly : ℝ) : UnitAddCircle)=w.2.2 at hy
  rw [hy]
end ClassicalSelectedFiniteDensitySequence
end
end LSV
