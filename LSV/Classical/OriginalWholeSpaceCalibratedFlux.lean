import LSV.Classical.OriginalWholeSpaceConditionalMoment

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Literal calibrated flux in physical space-time coordinates. Vanishing
approximate marginals, outside the expanding cells, are allowed. -/
def wholeSpaceCalibratedFlux (p V : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  V w*p w/(wholeSpaceFactorIntegral (fun z=>V z*p z) (w.1,w.2.1)/
    wholeSpaceFactorIntegral p (w.1,w.2.1))

namespace OriginalLSVCoefficientValues

/-- The actual whole-space density sequence has strong calibrated-flux
convergence once the positivity of its limiting price marginal is supplied.
This last premise must be discharged by identification with the scalar
target; it is deliberately explicit in this intermediate theorem. -/
theorem periodicEntropyFamily_calibrated_flux_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (hpm : Measurable p) (hp0 : ∀ w,0≤p w)
    (hp : Integrable p ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))
    (hpt : Tendsto (fun n=>∫ w,
      |d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-p w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0))
    (hq : ∀ᵐ tx ∂((compactTimeMeasure d.T).prod (volume : Measure ℝ)),
      0<wholeSpaceFactorIntegral p tx) :
    Tendsto (fun n=>∫ w,
      |wholeSpaceCalibratedFlux
        (d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n))
        (originalVarianceApproximation d.T (σ n) d.ell) w-
        Real.exp (d.ell w)*p w/d.wholeSpaceConditionalMoment p (w.1,w.2.1)|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) := by
  let pn:=fun n=>d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n)
  let vn:=fun n=>originalVarianceApproximation d.T (σ n) d.ell
  let P : (ℝ×ℝ)×ℝ→ℝ:=fun w=>p (w.1.1,(w.1.2,w.2))
  let V : (ℝ×ℝ)×ℝ→ℝ:=fun w=>Real.exp (d.ell (w.1.1,(w.1.2,w.2)))
  let Pn : ℕ→(ℝ×ℝ)×ℝ→ℝ:=fun n w=>pn n (w.1.1,(w.1.2,w.2))
  let Vn : ℕ→(ℝ×ℝ)×ℝ→ℝ:=fun n w=>vn n (w.1.1,(w.1.2,w.2))
  have hm := measurePreserving_prodAssoc (compactTimeMeasure d.T)
    (volume : Measure ℝ) (volume : Measure ℝ)
  have hPi := hm.integrable_comp_of_integrable hp
  have hPni (n : ℕ) := hm.integrable_comp_of_integrable
    (d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀ (σ n))
  have hP0 : ∀ᵐ w ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)),0≤P w :=
    ae_of_all _ (fun w=>hp0 (w.1.1,(w.1.2,w.2)))
  have hPn0 (n : ℕ) : ∀ᵐ w ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)),0≤Pn n w :=
    hm.quasiMeasurePreserving.ae (d.periodicEntropyFamilyDensity_nonnegative hT lam hlam.le μ₀ (σ n))
  have hw := d.periodicEntropyFamily_weighted_products_tendsto hT lam hlam μ₀ hi₀ σ hσ p hp hpt 0 1
  have hid (n : ℕ) (w : ℝ×(ℝ×ℝ)) := (d.centeredPrimitiveWeight_identification n w).1
  simp only [pow_one,hid] at hw
  have hVi := hm.integrable_comp_of_integrable hw.1
  have hVni (n : ℕ) := hm.integrable_comp_of_integrable (hw.2.1 n)
  have heP (n : ℕ) := hm.integral_comp' (fun w=>|pn n w-p w|)
  have heV (n : ℕ) := hm.integral_comp' (fun w=>|vn n w*pn n w-Real.exp (d.ell w)*p w|)
  have hPL1 : Tendsto (fun n=>∫ w,|Pn n w-P w|
      ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ))) atTop (𝓝 0) := by
    exact hpt.congr' (Eventually.of_forall (fun n=>(heP n).symm))
  have hVL1 : Tendsto (fun n=>∫ w,|Vn n w*Pn n w-V w*P w|
      ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ))) atTop (𝓝 0) := by
    exact hw.2.2.congr' (Eventually.of_forall (fun n=>(heV n).symm))
  have hc := Calibration.flux_L1_tendsto Pn Vn P V
    (fun n tx=>∫ y,Pn n (tx,y) ∂volume) (fun tx=>∫ y,P (tx,y) ∂volume)
    hPni hPi hPn0 hP0
    (fun n=>ae_of_all _ (fun w _=>Real.exp_pos _))
    (ae_of_all _ (fun w _=>Real.exp_pos _)) hVni hVi
    (fun _=>Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl hq hPL1 hVL1
  have hcoord : Measurable (fun w : (ℝ×ℝ)×ℝ=>(w.1.1,(w.1.2,w.2))) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hident := (Calibration.completedConditionalMoment_ae_identification P V
    (hpm.comp hcoord) (d.ell_measurable.exp.comp hcoord) hPi hP0
    (ae_of_all _ (fun w _=>Real.exp_pos _)) hVi).2
  have heq (n : ℕ) :
      (∫ w,|wholeSpaceCalibratedFlux (pn n) (vn n) w-
        Real.exp (d.ell w)*p w/d.wholeSpaceConditionalMoment p (w.1,w.2.1)|
        ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))=
      ∫ w,|Calibration.flux (ν := (volume : Measure ℝ)) (Pn n) (Vn n)
        (fun tx=>∫ y,Pn n (tx,y) ∂volume) w-
        Calibration.flux (ν := (volume : Measure ℝ)) P V (fun tx=>∫ y,P (tx,y) ∂volume) w|
        ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) := by
    refine (hm.integral_comp' (fun w=>|wholeSpaceCalibratedFlux (pn n) (vn n) w-
      Real.exp (d.ell w)*p w/d.wholeSpaceConditionalMoment p (w.1,w.2.1)|)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [hident] with w hw
    change |Calibration.flux (ν := volume) (Pn n) (Vn n)
      (fun tx=>∫ y,Pn n (tx,y) ∂volume) w-
      V w*P w/Calibration.completedConditionalMoment (ν := volume) P V w.1|=_
    rw [hw]
  simpa only [←heq,pn,vn] using hc

end OriginalLSVCoefficientValues
end
end LSV
