import LSV.SpatialSmoothCutoffBudgets

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LSV
noncomputable section

/-- The four spatial weights paired with the physical forward fluxes. -/
def spatialGeneratorJet (φ : ℝ×ℝ→ℝ) : Fin 4→ℝ×ℝ→ℝ :=
  ![fun z=>(partialX (partialX φ) z-partialX φ z)/2,
    partialY (partialX φ),fun z=>partialY (partialY φ) z/2,partialY φ]

theorem spatialGeneratorJet_smooth (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) :
    ContDiff ℝ ∞ (spatialGeneratorJet φ i) := by
  fin_cases i
  · exact ((smooth_partialX _ (smooth_partialX _ hφ)).sub (smooth_partialX _ hφ)).div_const 2
  · exact smooth_partialY _ (smooth_partialX _ hφ)
  · exact (smooth_partialY _ (smooth_partialY _ hφ)).div_const 2
  · exact smooth_partialY _ hφ

theorem spatialGeneratorJet_bound (φ : ℝ×ℝ→ℝ) (B : ℝ) (hB : 0≤B)
    (hb : ∀ i z,|spatialTestJet φ i z|≤B) (i : Fin 4) (z : ℝ×ℝ) :
    |spatialGeneratorJet φ i z|≤B := by
  have h1:=hb 1 z; have h2:=hb 2 z; have h3:=hb 3 z; have h4:=hb 4 z; have h5:=hb 5 z
  change |partialX φ z|≤B at h1
  change |partialY φ z|≤B at h2
  change |partialX (partialX φ) z|≤B at h3
  change |partialY (partialX φ) z|≤B at h4
  change |partialY (partialY φ) z|≤B at h5
  fin_cases i
  · change |(partialX (partialX φ) z-partialX φ z)/2|≤B
    rw [abs_div,show |(2:ℝ)|=2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (abs_sub _ _).trans (by linarith only [h1,h3])
  · exact h4
  · change |partialY (partialY φ) z/2|≤B
    rw [abs_div,show |(2:ℝ)|=2 by norm_num]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith only [h5,hB])
  · exact h2

theorem spatialCutoffTest_generator_tendsto (φ : ℝ×ℝ→ℝ) (i : Fin 4) (z : ℝ×ℝ) :
    Tendsto (fun n=>spatialGeneratorJet (spatialCutoffTest n φ) i z) atTop
      (𝓝 (spatialGeneratorJet φ i z)) := by
  have he (j : Fin 6) : Tendsto (fun n=>spatialTestJet (spatialCutoffTest n φ) j z)
      atTop (𝓝 (spatialTestJet φ j z)):=
    tendsto_const_nhds.congr' ((spatialCutoffTest_jet_eventuallyEq φ j z).mono
      (fun n hn=>hn.symm))
  fin_cases i
  · exact ((he 3).sub (he 1)).div_const 2
  · exact he 4
  · exact (he 5).div_const 2
  · exact he 2

/-- Cutoff removal needs only an integrable flux. No position moment and no
boundedness of that flux are required. -/
theorem spatialCutoffTest_flux_pairing_tendsto (μ : Measure (ℝ×(ℝ×ℝ)))
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Integrable F μ)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (B : ℝ) (hB : 0≤B)
    (hb : ∀ i z,|spatialTestJet φ i z|≤B) (i : Fin 4) :
    Integrable (fun w=>spatialGeneratorJet φ i w.2*F w) μ ∧
    Tendsto (fun n=>∫ w,spatialGeneratorJet (spatialCutoffTest n φ) i w.2*F w ∂μ) atTop
      (𝓝 (∫ w,spatialGeneratorJet φ i w.2*F w ∂μ)) := by
  have hm : AEStronglyMeasurable (fun w : ℝ×(ℝ×ℝ)=>spatialGeneratorJet φ i w.2) μ :=
    ((spatialGeneratorJet_smooth φ hφ i).continuous.comp continuous_snd).aestronglyMeasurable
  refine ⟨hF.bdd_mul hm (ae_of_all _ (fun w=>by
    simpa only [Real.norm_eq_abs] using spatialGeneratorJet_bound φ B hB hb i w.2)),?_⟩
  obtain ⟨M,hM,hbM⟩:=spatialCutoffTest_uniform_jet_bound φ hφ B hB hb
  apply tendsto_integral_of_dominated_convergence (fun w=>M*|F w|)
  · intro n
    exact (((spatialGeneratorJet_smooth _ (spatialCutoffTest_smooth n φ hφ) i).continuous.comp
      continuous_snd).aestronglyMeasurable).mul hF.aestronglyMeasurable
  · exact hF.abs.const_mul M
  · intro n
    exact ae_of_all _ (fun w=>by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right
        (spatialGeneratorJet_bound _ M hM (hbM n) i w.2) (abs_nonneg _))
  · exact ae_of_all _ (fun w=>(spatialCutoffTest_generator_tendsto φ i w.2).mul_const (F w))

theorem spatialCutoffTest_probability_pairing_tendsto (μ : ProbabilityMeasure (ℝ×ℝ))
    (φ : ℝ×ℝ→ℝ) (hφ : Continuous φ) (B : ℝ) (hb : ∀ z,|φ z|≤B) :
    Tendsto (fun n=>∫ z,spatialCutoffTest n φ z ∂(μ : Measure (ℝ×ℝ))) atTop
      (𝓝 (∫ z,φ z ∂(μ : Measure (ℝ×ℝ)))) := by
  apply tendsto_integral_of_dominated_convergence (fun _=>B)
  · intro n
    exact ((spatialSmoothCutoff_smooth n).continuous.mul hφ).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    refine ae_of_all _ (fun z=>?_)
    rw [Real.norm_eq_abs,spatialCutoffTest,abs_mul,
      abs_of_nonneg (spatialSmoothCutoff_bounds n z).1]
    exact (mul_le_mul_of_nonneg_right (spatialSmoothCutoff_bounds n z).2 (abs_nonneg _)).trans
      (by simpa only [one_mul] using hb z)
  · exact ae_of_all _ (fun z=>tendsto_const_nhds.congr'
      ((spatialCutoffTest_jet_eventuallyEq φ 0 z).mono (fun n hn=>hn.symm)))

end
end LSV
