import LSV.FactorEnvelopeTimewise
import LSV.Classical.FactorScalarBudgetTransfer

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Occupation equality determines each Borel nonnegative physical envelope
moment at almost every time, even when either moment is infinite. -/
theorem factorLaw_physical_envelope_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (U : ℝ × ℝ → ℝ≥0∞) (hU : Measurable U) :
    (fun t => ∫⁻ z, U (t,circleFactorRepresentative g z)
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle)) =ᵐ[compactTimeMeasure g.T]
    (fun t => ∫⁻ z, ENNReal.ofReal (L.density (t,z))*U (t,z.2)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly) := by
  have hr : Measurable (circleFactorRepresentative g) := measurable_const.mul
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable)
  have hUm : Measurable (fun w : ℝ × UnitAddCircle => U (w.1,circleFactorRepresentative g w.2)) :=
    hU.comp (measurable_fst.prodMk (hr.comp measurable_snd))
  have hF : Measurable (fun t => ∫⁻ z, U (t,circleFactorRepresentative g z)
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle)) :=
    hUm.lintegral_kernel_prod_right' (κ := narrowContinuousKernel
      (S.torusFactorLaw hg L) (S.torusFactorLaw_continuous hg L))
  have hP : Measurable (fun w : ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal (L.density w)*U (w.1,w.2.2)) :=
    (Lp.stronglyMeasurable L.density).measurable.ennreal_ofReal.mul
      (hU.comp (measurable_fst.prodMk measurable_snd.snd))
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hF hP.lintegral_prod_right'
  intro s hs _
  let W : ℝ × ℝ → ℝ≥0∞ := (Prod.fst ⁻¹' s).indicator U
  have hW : Measurable W := hU.indicator (hs.preimage measurable_fst)
  have he := S.factorLaw_physical_envelope_transfer hg L W hW
  have hleft : (∫⁻ t, ∫⁻ z, W (t,circleFactorRepresentative g z)
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T)=
      ∫⁻ t in s, ∫⁻ z, U (t,circleFactorRepresentative g z)
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T := by
    rw [← lintegral_indicator hs]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ s <;> simp [W,ht]
  have hright : (∫⁻ w, ENNReal.ofReal (L.density w)*W (w.1,w.2.2) ∂S.occupationBase)=
      ∫⁻ t in s, ∫⁻ z, ENNReal.ofReal (L.density (t,z))*U (t,z.2)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly ∂compactTimeMeasure g.T := by
    rw [← lintegral_indicator hs]
    change (∫⁻ w, ENNReal.ofReal (L.density w)*W (w.1,w.2.2)
      ∂(compactTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly))=_
    refine (lintegral_prod _ ((Lp.stronglyMeasurable L.density).measurable.ennreal_ofReal.mul
      (hW.comp (measurable_fst.prodMk measurable_snd.snd))).aemeasurable).trans ?_
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ s <;> simp [W,ht]
  exact hleft.symm.trans (he.trans hright)
end ClassicalSelectedFiniteDensitySequence
end
end LSV
