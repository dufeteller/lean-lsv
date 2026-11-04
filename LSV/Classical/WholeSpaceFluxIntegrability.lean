import LSV.Classical.OriginalWholeSpaceCalibratedFlux
import LSV.MixedFluxConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The calibrated physical flux is integrable and nonnegative even when
the marginal vanishes outside the centered cells. No inverse moment of
the conditional denominator or strict positivity of the marginal is used. -/
theorem wholeSpaceCalibratedFlux_integrable_nonnegative
    (T : ℝ) (p V : ℝ×(ℝ×ℝ)→ℝ)
    (hp : Integrable p ((compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ))))
    (hp0 : ∀ᵐ w ∂((compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ))),0≤p w)
    (hV : ∀ᵐ w ∂((compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ))),p w≠0→0<V w)
    (hVp : Integrable (fun w=>V w*p w)
      ((compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ)))) :
    Integrable (wholeSpaceCalibratedFlux p V)
      ((compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ))) ∧
    (∀ᵐ w ∂((compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ))),
      0≤wholeSpaceCalibratedFlux p V w) := by
  let P : (ℝ×ℝ)×ℝ→ℝ:=fun w=>p (w.1.1,(w.1.2,w.2))
  let Q : (ℝ×ℝ)×ℝ→ℝ:=fun w=>V (w.1.1,(w.1.2,w.2))
  have hm:=measurePreserving_prodAssoc (compactTimeMeasure T)
    (volume : Measure ℝ) (volume : Measure ℝ)
  have hcal:=Calibration.integrable_flux_nonnegative_marginal P Q
    (fun tx=>∫ y,P (tx,y) ∂volume)
    (hm.integrable_comp_of_integrable hp) (hm.quasiMeasurePreserving.ae hp0)
    (hm.quasiMeasurePreserving.ae hV) (hm.integrable_comp_of_integrable hVp)
    Filter.EventuallyEq.rfl
  refine ⟨(hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hcal.1,?_⟩
  exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc hm).quasiMeasurePreserving.ae hcal.2.2.1

end
end LSV
