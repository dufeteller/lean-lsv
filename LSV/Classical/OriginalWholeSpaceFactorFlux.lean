import LSV.Classical.OriginalWholeSpaceWeightedProducts

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Both factor fluxes are identified for the same already extracted
density. Drift is allowed to be unbounded, and no derivative of it is used. -/
theorem periodicEntropyFamily_factor_fluxes_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (hp : Integrable p ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))
    (hpt : Tendsto (fun n=>∫ w,
      |d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-p w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0)) :
    Integrable (fun w=>d.b (w.1,w.2.2)*p w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    Integrable (fun w=>d.eta (w.1,w.2.2)^2*p w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    Tendsto (fun n=>∫ w,
      |originalDriftApproximation d.T (σ n) d.b (w.1,w.2.2)*
        d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-d.b (w.1,w.2.2)*p w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ w,
      |(originalDiffusionApproximation d.T d.etaMax (σ n) d.eta (w.1,w.2.2))^2*
        d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-d.eta (w.1,w.2.2)^2*p w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) := by
  have hd := d.periodicEntropyFamily_weighted_products_tendsto hT lam hlam μ₀ hi₀ σ hσ p hp hpt 3 1
  have hid (n : ℕ) (w : ℝ×(ℝ×ℝ)) := (d.centeredPrimitiveWeight_identification n w).2.2.2
  simp only [pow_one,hid] at hd
  change Integrable (fun w=>d.b (w.1,w.2.2)*p w) _ ∧ _ at hd
  have he := originalDiffusionApproximation_properties d.T d.etaMax d.etaMax_pos d.eta
    d.eta_measurable d.eta_bounds d.eta_inverse_growth
  have heta := factor_statement_lift d.T _ he.2.2.2.2
  have heprod := bounded_multiplier_L1
    (fun n=>d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n))
    (fun n w=>(originalDiffusionApproximation d.T d.etaMax (σ n) d.eta (w.1,w.2.2))^2)
    p (fun w=>d.eta (w.1,w.2.2)^2) (d.etaMax^2)
    (fun n=>d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀ (σ n)) hp
    (fun n=>(((he.1 (σ n)).continuous.measurable.comp
      (measurable_fst.prodMk measurable_snd.snd)).pow_const 2).aestronglyMeasurable)
    ((d.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd)).pow_const 2).aestronglyMeasurable
    (sq_nonneg _) (fun n=>ae_of_all _ (fun w=>by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (he.2.2.1 (σ n) (w.1,w.2.2)).1.le
        (he.2.2.1 (σ n) (w.1,w.2.2)).2 2))
    (heta.mono (fun w hw=>(hw.comp hσ.tendsto_atTop).pow 2)) hpt
  exact ⟨hd.1,heprod.1,hd.2.2,heprod.2⟩

end OriginalLSVCoefficientValues
end
end LSV
