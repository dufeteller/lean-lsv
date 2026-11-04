import LSV.Classical.OriginalWholeSpaceFluxCore
import LSV.ConditionalPerspectiveWeightConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Physical-coordinate raw-price perspective multiplier. Its moment
budget is not part of a coefficient assumption: it must be derived. -/
def wholeSpacePerspectiveWeight (p V : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  Calibration.perspectiveWeight (ν := (volume : Measure ℝ))
    (fun z : (ℝ×ℝ)×ℝ=>p (z.1.1,(z.1.2,z.2)))
    (fun z : (ℝ×ℝ)×ℝ=>V (z.1.1,(z.1.2,z.2))) ((w.1,w.2.1),w.2.2)

namespace OriginalLSVCoefficientValues

/-- Conditional bridge for the same actual density. The sole outstanding
weight premise here is its displayed quadratic budget; all other moments,
positivity, marginals and convergences are discharged from original data.
This intermediate lemma is not a completed global gradient theorem. -/
theorem WholeSpaceDensityCurve.priceWeight_tendsto
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceFluxCore C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (B : ℝ)
    (hci : ∀ n,Integrable (fun w=>
      |wholeSpacePerspectiveWeight
        (d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n))
        (originalVarianceApproximation d.T (C.subsequence n) d.ell) w|^(2:ℝ)*
          d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n) w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))
    (hcb : ∀ n,(∫ w,
      |wholeSpacePerspectiveWeight
        (d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n))
        (originalVarianceApproximation d.T (C.subsequence n) d.ell) w|^(2:ℝ)*
          d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n) w
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))≤B) :
    Integrable (fun w=>wholeSpacePerspectiveWeight C.density (fun u=>Real.exp (d.ell u)) w*C.density w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    Tendsto (fun n=>∫ w,
      |wholeSpacePerspectiveWeight
        (d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n))
        (originalVarianceApproximation d.T (C.subsequence n) d.ell) w*
          d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n) w-
        wholeSpacePerspectiveWeight C.density (fun u=>Real.exp (d.ell u)) w*C.density w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) := by
  let pn:=fun n=>d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n)
  let vn:=fun n=>originalVarianceApproximation d.T (C.subsequence n) d.ell
  let P : (ℝ×ℝ)×ℝ→ℝ:=fun z=>C.density (z.1.1,(z.1.2,z.2))
  let V : (ℝ×ℝ)×ℝ→ℝ:=fun z=>Real.exp (d.ell (z.1.1,(z.1.2,z.2)))
  let Pn : ℕ→(ℝ×ℝ)×ℝ→ℝ:=fun n z=>pn n (z.1.1,(z.1.2,z.2))
  let Vn : ℕ→(ℝ×ℝ)×ℝ→ℝ:=fun n z=>vn n (z.1.1,(z.1.2,z.2))
  have hm:=measurePreserving_prodAssoc (compactTimeMeasure d.T) (volume : Measure ℝ) (volume : Measure ℝ)
  have hc : Measurable (fun z : (ℝ×ℝ)×ℝ=>(z.1.1,(z.1.2,z.2))) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hpn (n : ℕ):=hm.integrable_comp_of_integrable
    (d.periodicEntropyFamilyDensity_integrable hT lam hlam μ₀ (C.subsequence n))
  have hpn0 (n : ℕ):=hm.quasiMeasurePreserving.ae
    (d.periodicEntropyFamilyDensity_nonnegative hT lam hlam μ₀ (C.subsequence n))
  have hwV:=d.periodicEntropyFamily_weighted_products_tendsto hT lam hlampos μ₀ hi₀
    C.subsequence C.strictMono C.density C.integrable C.strong_density 0 1
  have hwI:=d.periodicEntropyFamily_weighted_products_tendsto hT lam hlampos μ₀ hi₀
    C.subsequence C.strictMono C.density C.integrable C.strong_density 1 1
  have hVident (n : ℕ) (w : ℝ×(ℝ×ℝ)):=(d.centeredPrimitiveWeight_identification n w).1
  have hIident (n : ℕ) (w : ℝ×(ℝ×ℝ)):=(d.centeredPrimitiveWeight_identification n w).2.1
  simp only [pow_one,hVident] at hwV
  simp only [pow_one,hIident] at hwI
  have hv:=originalLogVarianceApproximation_properties d.T d.ell d.ell_measurable d.ell_subquadratic
  have hVm (n : ℕ) : Measurable (Vn n) :=
    ((hv.1 (C.subsequence n)).continuous.measurable.exp).comp hc
  have hva:=hv.2.2.2.2.2.mono (fun w hw=>hw.2.comp C.strictMono.tendsto_atTop)
  rw [←compactTime_prod_volume] at hva
  have hpt : Tendsto (fun n=>∫ z,|Pn n z-P z|
      ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ))) atTop (𝓝 0) :=
    C.strong_density.congr' (Eventually.of_forall (fun n=>
      (hm.integral_comp' (fun w=>|pn n w-C.density w|)).symm))
  have hVt : Tendsto (fun n=>∫ z,|Vn n z*Pn n z-V z*P z|
      ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ))) atTop (𝓝 0) :=
    hwV.2.2.congr' (Eventually.of_forall (fun n=>
      (hm.integral_comp' (fun w=>|vn n w*pn n w-Real.exp (d.ell w)*C.density w|)).symm))
  have hIt : Tendsto (fun n=>∫ z,|(Vn n z)⁻¹*Pn n z-(V z)⁻¹*P z|
      ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ))) atTop (𝓝 0) :=
    hwI.2.2.congr' (Eventually.of_forall (fun n=>
      (hm.integral_comp' (fun w=>|(vn n w)⁻¹*pn n w-(Real.exp (d.ell w))⁻¹*C.density w|)).symm))
  obtain ⟨hi,ht⟩:=Calibration.perspectiveWeight_L1_tendsto Pn Vn P V B hpn
    (hm.integrable_comp_of_integrable C.integrable) hpn0
    (fun n=>(hVm n).aestronglyMeasurable) (d.ell_measurable.exp.comp hc).aestronglyMeasurable
    (ae_of_all _ (fun _=>Real.exp_pos _))
    (fun n=>hm.integrable_comp_of_integrable (hwV.2.1 n)) (hm.integrable_comp_of_integrable hwV.1)
    (fun n=>hm.integrable_comp_of_integrable (hwI.2.1 n)) (hm.integrable_comp_of_integrable hwI.1)
    H.marginal_positive (hm.quasiMeasurePreserving.ae C.ae_density) (hm.quasiMeasurePreserving.ae hva)
    hpt hVt hIt (fun n=>hm.integrable_comp_of_integrable (hci n))
    (fun n=>by
      have hh:=((hm.integral_comp' (fun w=>|wholeSpacePerspectiveWeight (pn n) (vn n) w|^(2:ℝ)*pn n w)).le.trans (hcb n))
      exact hh)
  refine ⟨(hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hi,?_⟩
  exact ht.congr' (Eventually.of_forall (fun n=>
    hm.integral_comp' (fun w=>|wholeSpacePerspectiveWeight (pn n) (vn n) w*pn n w-
      wholeSpacePerspectiveWeight C.density (fun u=>Real.exp (d.ell u)) w*C.density w|)))

end OriginalLSVCoefficientValues
end
end LSV
