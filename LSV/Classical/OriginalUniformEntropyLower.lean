import LSV.Classical.ActualGaussianEntropyLower
import LSV.Classical.GaussianTimewiseBudgets
import LSV.Classical.ActualEntropyBVTraces

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A uniform lower bound for the actual conditional entropies on expanding
tori. The constant is chosen before the approximation and the strong limit.
Only the original factor exponential moment is used; the price has no added
moment assumption. -/
theorem classical_actual_uniform_entropy_lower (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂compactTimeMeasure d.T, -C ≤ S.limitConditionalEntropy L t := by
  obtain ⟨B,hB,hbound⟩ :=
    d.classical_actual_uniform_factor_second_moment hT lam hlam μ₀ hi₀
  refine ⟨B+|Real.log (Real.sqrt Real.pi)|, by positivity, ?_⟩
  intro n
  dsimp only
  intro S L
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  have he := S.actual_limit_entropy_gaussian_lower L (g.initial.Ly/2)
  filter_upwards [he,hbound n S L] with t het hbt
  linarith [le_abs_self (Real.log (Real.sqrt Real.pi))]

/-- The same BV entropy representative and weak-gradient energy inherit
the uniform lower bound, at every interior time and at the terminal trace.
This removes the period-dependent log(Ly) from the energy estimate. No
uniform upper bound or uniform source estimate is claimed in this lemma. -/
theorem classical_actual_uniform_BV_entropy_lower (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∃ r : S.DissipationRepresentative L, ∃ H : ℝ → ℝ, ∃ hterminal : ℝ,
        S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 d.T)] H ∧
        LocallyBoundedVariationOn H (Ioo 0 d.T) ∧
        (∀ t ∈ Ioo 0 d.T, ContinuousWithinAt H (Ici t) t) ∧
        (∀ t ∈ Ioo 0 d.T, -C ≤ H t) ∧
        Tendsto H (𝓝[<] d.T) (𝓝 hterminal) ∧
        -C ≤ hterminal ∧
        (∀ s ∈ Ioo 0 d.T, ∀ t ∈ Ioo 0 d.T, s ≤ t →
          H t-H s+((1-g.rhoStar)/8)*(∫ x in s..t, r.timeEnergy x) ≤
            ∫ x in s..t, S.limitEntropySource L x) ∧
        (∀ s ∈ Ioo 0 d.T,
          ((1-g.rhoStar)/8)*(∫ x in s..d.T, r.timeEnergy x) ≤
            H s+C+(∫ x in s..d.T, S.limitEntropySource L x)) := by
  obtain ⟨C,hC,hbound⟩ :=
    d.classical_actual_uniform_entropy_lower hT lam hlam μ₀ hi₀
  refine ⟨C,hC,?_⟩
  intro n
  dsimp only
  intro S L
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  obtain ⟨r,H,hterminal,he,hBV,hr,_,ht,hi,hend⟩ := S.actual_entropy_BV_and_trace hg L
  have hl : ∀ᵐ t ∂volume.restrict (Ioo 0 d.T), -C ≤ S.limitConditionalEntropy L t :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hbound n S L)
  have hlH : ∀ᵐ t ∂volume.restrict (Ioo 0 d.T), -C ≤ H t := by
    filter_upwards [he,hl] with t het hlt
    rwa [← het]
  have hlower : ∀ t ∈ Ioo 0 d.T, -C ≤ H t :=
    fun t ht => right_continuous_lower_of_ae H 0 d.T (-C) t ht (hr t ht) hlH
  have hlterminal : -C ≤ hterminal := by
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT hT] with t htx
    exact hlower t htx
  refine ⟨r,H,hterminal,he,hBV,hr,hlower,ht,hlterminal,hi,?_⟩
  intro s hs
  have hh := hend s hs
  change hterminal-H s+((1-g.rhoStar)/8)*(∫ x in s..d.T, r.timeEnergy x) ≤
    ∫ x in s..d.T, S.limitEntropySource L x at hh
  linarith

end OriginalLSVCoefficientValues
end
end LSV
