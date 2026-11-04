import LSV.Classical.OriginalUniformEntropyLower
import LSV.Classical.WeakEntropyCoercivityUniform
import LSV.Classical.ActualUniformEntropyFromBudgets

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Uniform entropy and weak dissipation for the concrete original family.
The lower bound and the weak coercivity are derived internally from the
original factor moment. The only remaining analytical premise is the
explicit uniform positive-time SOURCE budget; it is not concealed in a
solution or coercivity structure. -/
theorem classical_actual_uniform_entropy_energy_of_source_budget
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 < lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ)))
    (δ R : ℝ) (hδ : 0 < δ) (hδT : δ < d.T)
    (hsource : ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      (∫ t in (δ/2)..d.T, |S.limitEntropySource L t|) ≤ R) :
    ∃ C U B : ℝ, 0 ≤ C ∧ 0 ≤ U ∧ 0 ≤ B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ r : S.DissipationRepresentative L, ∃ H : ℝ → ℝ, ∃ hterminal : ℝ,
        S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 d.T)] H ∧
        LocallyBoundedVariationOn H (Ioo 0 d.T) ∧
        (∀ t ∈ Ioo 0 d.T, ContinuousWithinAt H (Ici t) t) ∧
        Tendsto H (𝓝[<] d.T) (𝓝 hterminal) ∧
        (∀ t ∈ Ico δ d.T, -C ≤ H t ∧ H t ≤ U) ∧
        -C ≤ hterminal ∧ hterminal ≤ U ∧
        (∫ t in δ..d.T, r.timeEnergy t) ≤ B := by
  obtain ⟨C,hC,hlower⟩ := d.classical_actual_uniform_entropy_lower hT lam hlam μ₀ hi₀
  obtain ⟨Q,hQ,hcoercive⟩ := d.classical_actual_uniform_weak_entropy_coercivity
    hT lam hlam μ₀ hi₀
  let c := (1-d.rhoStar)/8
  have hc : 0 < c := by dsimp [c]; linarith [d.rhoStar_lt_one]
  let Θ := max (Real.log 2) (-1/2*Real.log (2*(c/(4*Q))*(δ-δ/2)))
  refine ⟨C,max (2*R+Θ) 0,max ((2*R+Θ+C)/c) 0,hC,le_max_right _ _,le_max_right _ _,?_⟩
  intro n
  dsimp only
  intro S L r
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  have hlow : ∀ᵐ t ∂volume.restrict (Ioo 0 g.T), -C ≤ S.limitConditionalEntropy L t :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hlower n S L)
  have hsub : Icc (δ/2) δ ⊆ Ioc 0 d.T := by
    intro t ht
    exact ⟨(by positivity : (0:ℝ) < δ/2).trans_le ht.1,ht.2.trans hδT.le⟩
  have hcoer : ∀ᵐ t ∂volume.restrict (Icc (δ/2) δ),
      Real.log 2 ≤ S.limitConditionalEntropy L t →
        Real.exp (2*S.limitConditionalEntropy L t) ≤ 4*Q*r.timeEnergy t :=
    ae_restrict_of_ae_restrict_of_subset hsub (hcoercive n S L r)
  obtain ⟨H,hterminal,he,hBV,hr,ht,hbounds,hlo,hup,henergy⟩ :=
    r.actual_uniform_entropy_energy_of_budgets hg δ C Q R hδ hδT hQ hlow hcoer (hsource n S L)
  change (∀ t ∈ Ico δ d.T, -C ≤ H t ∧ H t ≤ 2*R+Θ) at hbounds
  change hterminal ≤ 2*R+Θ at hup
  change c*(∫ t in δ..d.T, r.timeEnergy t) ≤ 2*R+Θ+C at henergy
  refine ⟨H,hterminal,he,hBV,hr,ht,?_,hlo,hup.trans (le_max_left _ _),?_⟩
  · intro t htt
    exact ⟨(hbounds t htt).1,(hbounds t htt).2.trans (le_max_left _ _)⟩
  · apply le_trans _ (le_max_left _ _)
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using henergy

end OriginalLSVCoefficientValues
end
end LSV
