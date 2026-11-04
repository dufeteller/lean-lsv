import LSV.Classical.OriginalPerspectiveWeightIdentification

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Strict positivity of the raw-price weight follows from the same
positive marginal and the two genuine conditional moments. It is not a
new lower-bound hypothesis, and no uniform positive lower bound is claimed. -/
theorem WholeSpaceDensityCurve.priceWeight_positive
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceFluxCore C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ))) :
    ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),
      0<wholeSpacePerspectiveWeight C.density (fun u=>Real.exp (d.ell u)) w := by
  let P : (ℝ×ℝ)×ℝ→ℝ:=fun z=>C.density (z.1.1,(z.1.2,z.2))
  let V : (ℝ×ℝ)×ℝ→ℝ:=fun z=>Real.exp (d.ell (z.1.1,(z.1.2,z.2)))
  let q:=fun tx=>∫ y,P (tx,y) ∂volume
  have hm:=measurePreserving_prodAssoc (compactTimeMeasure d.T) (volume : Measure ℝ) (volume : Measure ℝ)
  have hwV:=d.periodicEntropyFamily_weighted_products_tendsto hT lam hlampos μ₀ hi₀
    C.subsequence C.strictMono C.density C.integrable C.strong_density 0 1
  have hwI:=d.periodicEntropyFamily_weighted_products_tendsto hT lam hlampos μ₀ hi₀
    C.subsequence C.strictMono C.density C.integrable C.strong_density 1 1
  simp only [pow_one] at hwV hwI
  have hp0 : ∀ᵐ z ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)),0≤P z:=
    ae_of_all _ (fun z=>C.nonnegative (z.1.1,(z.1.2,z.2)))
  have hM:=Calibration.conditional_moment_positive P V q hp0
    (ae_of_all _ (fun _ _=>Real.exp_pos _)) (hm.integrable_comp_of_integrable hwV.1)
    Filter.EventuallyEq.rfl H.marginal_positive
  have hI:=Calibration.conditional_moment_positive P (fun z=>(V z)⁻¹) q hp0
    (ae_of_all _ (fun _ _=>inv_pos.mpr (Real.exp_pos _))) (hm.integrable_comp_of_integrable hwI.1)
    Filter.EventuallyEq.rfl H.marginal_positive
  have hpw : ∀ᵐ z ∂(((compactTimeMeasure d.T).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)),
      0<Calibration.perspectiveWeight (ν := (volume : Measure ℝ)) P V z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM,
      Measure.quasiMeasurePreserving_fst.ae hI] with z hMz hIz
    change 0<(_/q z.1)^2*(_/q z.1)/V z
    change 0<(_/q z.1) at hMz hIz
    exact div_pos (mul_pos (sq_pos_of_pos hMz) hIz) (Real.exp_pos _)
  exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc hm).quasiMeasurePreserving.ae hpw

end OriginalLSVCoefficientValues
end
end LSV
