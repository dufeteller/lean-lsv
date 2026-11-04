import LSV.BorelCompletedCalibration
import LSV.Classical.OriginalWholeSpaceMarginalConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A concrete Borel completion of the conditional moment of the common
whole-space density. This is the original price-dependent variance. -/
def wholeSpaceConditionalMoment (d : OriginalLSVCoefficientValues)
    (p : ℝ×(ℝ×ℝ)→ℝ) : ℝ×ℝ→ℝ :=
  Calibration.completedConditionalMoment (ν := (volume : Measure ℝ))
    (fun w : (ℝ×ℝ)×ℝ=>p (w.1.1,(w.1.2,w.2)))
    (fun w=>Real.exp (d.ell (w.1.1,(w.1.2,w.2))))

/-- The actual density limit determines a positive finite Borel moment.
Its completed flux has the exact marginal. Exceptional zero-marginal
fibres are handled by the general identification proof, not by a new
strict-positivity premise on the limiting marginal. -/
theorem periodicEntropyFamily_limit_conditional_moment
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (hpm : Measurable p) (hp0 : ∀ w,0≤p w)
    (hp : Integrable p ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))
    (hpt : Tendsto (fun n=>∫ w,
      |d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-p w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0)) :
    Measurable (d.wholeSpaceConditionalMoment p) ∧
    (∀ tx,0<d.wholeSpaceConditionalMoment p tx) ∧
    (∀ᵐ tx ∂((compactTimeMeasure d.T).prod (volume : Measure ℝ)),
      wholeSpaceFactorIntegral p tx≠0→d.wholeSpaceConditionalMoment p tx=
        wholeSpaceFactorIntegral (fun w=>Real.exp (d.ell w)*p w) tx/wholeSpaceFactorIntegral p tx) ∧
    Integrable (fun w=>Real.exp (d.ell w)*p w/d.wholeSpaceConditionalMoment p (w.1,w.2.1))
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    (∀ᵐ tx ∂((compactTimeMeasure d.T).prod (volume : Measure ℝ)),
      (∫ y,Real.exp (d.ell (tx.1,(tx.2,y)))*p (tx.1,(tx.2,y))/
        d.wholeSpaceConditionalMoment p tx ∂volume)=wholeSpaceFactorIntegral p tx) := by
  have hm := measurePreserving_prodAssoc (compactTimeMeasure d.T)
    (volume : Measure ℝ) (volume : Measure ℝ)
  let P : (ℝ×ℝ)×ℝ→ℝ:=fun w=>p (w.1.1,(w.1.2,w.2))
  let V : (ℝ×ℝ)×ℝ→ℝ:=fun w=>Real.exp (d.ell (w.1.1,(w.1.2,w.2)))
  have hcoord : Measurable (fun w : (ℝ×ℝ)×ℝ=>(w.1.1,(w.1.2,w.2))) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hPm : Measurable P:=hpm.comp hcoord
  have hVm : Measurable V:=d.ell_measurable.exp.comp hcoord
  have hPi : Integrable P (((compactTimeMeasure d.T).prod volume).prod volume):=
    hm.integrable_comp_of_integrable hp
  have hP0 : ∀ᵐ w ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)),0≤P w :=
    ae_of_all _ (fun w=>hp0 (w.1.1,(w.1.2,w.2)))
  have hVpos : ∀ᵐ w ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)),
      P w≠0→0<V w:=ae_of_all _ (fun w _=>Real.exp_pos _)
  have hw := (d.periodicEntropyFamily_weighted_products_tendsto
    hT lam hlam μ₀ hi₀ σ hσ p hp hpt 0 1).1
  simp only [pow_one] at hw
  have hVi : Integrable (fun w=>V w*P w)
      (((compactTimeMeasure d.T).prod volume).prod volume) :=
    hm.integrable_comp_of_integrable hw
  have hid := Calibration.completedConditionalMoment_ae_identification P V hPm hVm hPi hP0 hVpos hVi
  have hcal := Calibration.completedConditionalMoment_calibration P V hPm hVm hPi hP0 hVpos hVi
  refine ⟨Calibration.completedConditionalMoment_measurable P V hPm hVm,
    fun tx=>Calibration.completedConditionalMoment_positive P V tx,hid.1,?_,hcal.2.1⟩
  exact (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hcal.1

end OriginalLSVCoefficientValues
end
end LSV
