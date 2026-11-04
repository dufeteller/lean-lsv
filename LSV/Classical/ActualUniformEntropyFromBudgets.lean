import LSV.Classical.ActualWeakCoercivityEntry

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- The quantitative outer-limit estimate uses only the inverse moment
constant Q, the entropy lower bound C, and a positive-time source budget R.
It is applied to the actual weak entropy and the same actual derivative
fields. All three budget premises remain explicit until supplied from the
original coefficients; this lemma does not assert that connection. -/
theorem actual_uniform_entropy_energy_of_budgets (hg : g.SmoothFactorTimeProfile)
    (δ C Q R : ℝ) (hδ : 0 < δ) (hδT : δ < g.T) (hQ : 0 < Q)
    (hlower : ∀ᵐ t ∂volume.restrict (Ioo 0 g.T), -C ≤ S.limitConditionalEntropy L t)
    (hcoercive : ∀ᵐ t ∂volume.restrict (Icc (δ/2) δ),
      Real.log 2 ≤ S.limitConditionalEntropy L t →
        Real.exp (2*S.limitConditionalEntropy L t) ≤ 4*Q*r.timeEnergy t)
    (hsource : (∫ x in (δ/2)..g.T, |S.limitEntropySource L x|) ≤ R) :
    let Θ := max (Real.log 2)
      (-1/2*Real.log (2*(((1-g.rhoStar)/8)/(4*Q))*(δ-δ/2)))
    ∃ H : ℝ → ℝ, ∃ hterminal : ℝ,
      S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 g.T)] H ∧
      LocallyBoundedVariationOn H (Ioo 0 g.T) ∧
      (∀ t ∈ Ioo 0 g.T, ContinuousWithinAt H (Ici t) t) ∧
      Tendsto H (𝓝[<] g.T) (𝓝 hterminal) ∧
      (∀ t ∈ Ico δ g.T, -C ≤ H t ∧ H t ≤ 2*R+Θ) ∧
      -C ≤ hterminal ∧ hterminal ≤ 2*R+Θ ∧
      ((1-g.rhoStar)/8)*(∫ x in δ..g.T, r.timeEnergy x) ≤ 2*R+Θ+C := by
  dsimp only
  let Θ := max (Real.log 2)
    (-1/2*Real.log (2*(((1-g.rhoStar)/8)/(4*Q))*(δ-δ/2)))
  obtain ⟨H,hterminal,he,hBV,hr,ht,hi,hend,hentry⟩ :=
    r.actual_BV_entry_from_weak_coercivity hg
  have hhalf : 0 < δ/2 := by positivity
  have hhalfδ : δ/2 < δ := by linarith
  have hsourcei := S.actual_limit_entropy_source_integrable hg L
  have habsi := active_time_intervalIntegrable hsourcei.abs (δ/2) g.T hhalf
    (hhalfδ.le.trans hδT.le) le_rfl
  have hsourceabs (s t : ℝ) (hs : δ/2 ≤ s) (hst : s ≤ t) (ht : t ≤ g.T) :
      (∫ x in s..t, |S.limitEntropySource L x|) ≤ R :=
    (intervalIntegral.integral_mono_interval hs hst ht
      (ae_of_all _ (fun _ => abs_nonneg _)) habsi).trans hsource
  have hsourceupper (s t : ℝ) (hs : δ/2 ≤ s) (hst : s ≤ t) (ht : t ≤ g.T) :
      (∫ x in s..t, S.limitEntropySource L x) ≤ R := by
    refine (intervalIntegral.integral_mono_on hst
      (active_time_intervalIntegrable hsourcei s t (hhalf.trans_le hs) hst ht)
      (active_time_intervalIntegrable hsourcei.abs s t (hhalf.trans_le hs) hst ht)
      (fun _ _ => le_abs_self _)).trans (hsourceabs s t hs hst ht)
  have hδupper : H δ ≤ R+Θ := by
    have hh := hentry (δ/2) δ Q hhalf hhalfδ hδT hQ hcoercive
    have hb := hsourceabs (δ/2) δ le_rfl hhalfδ.le hδT.le
    change H δ ≤ (∫ x in (δ/2)..δ, |S.limitEntropySource L x|)+Θ at hh
    linarith
  have hlowH : ∀ᵐ t ∂volume.restrict (Ioo 0 g.T), -C ≤ H t := by
    filter_upwards [he,hlower] with t het hlt
    rwa [← het]
  have hl : ∀ t ∈ Ioo 0 g.T, -C ≤ H t :=
    fun t ht => right_continuous_lower_of_ae H 0 g.T (-C) t ht (hr t ht) hlowH
  have henergy0 (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ g.T) :
      0 ≤ ∫ x in s..t, r.timeEnergy x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hst
    have hsub : Icc s t ⊆ Ioc 0 g.T :=
      fun x hx => ⟨hs.trans_le hx.1,hx.2.trans ht⟩
    exact ae_restrict_of_ae_restrict_of_subset hsub
      (r.timeEnergy_nonnegative hg)
  have hc : 0 ≤ (1-g.rhoStar)/8 := by linarith [g.rhoStar_lt_one]
  have hu : ∀ t ∈ Ico δ g.T, H t ≤ 2*R+Θ := by
    intro t htt
    have hh := hi δ ⟨hδ,hδT⟩ t ⟨hδ.trans_le htt.1,htt.2⟩ htt.1
    have hb := hsourceupper δ t hhalfδ.le htt.1 htt.2.le
    have hpos := mul_nonneg hc (henergy0 δ t hδ htt.1 htt.2.le)
    linarith
  have hlterminal : -C ≤ hterminal := by
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT g.positive_T] with t htx
    exact hl t htx
  have huterminal : hterminal ≤ 2*R+Θ := by
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT hδT] with t htx
    exact hu t ⟨htx.1.le,htx.2⟩
  refine ⟨H,hterminal,he,hBV,hr,ht,?_,hlterminal,huterminal,?_⟩
  · intro t htt
    exact ⟨hl t ⟨hδ.trans_le htt.1,htt.2⟩,hu t htt⟩
  · have hh := hend δ ⟨hδ,hδT⟩
    have hb := hsourceupper δ g.T hhalfδ.le hδT.le le_rfl
    change ((1-g.rhoStar)/8)*(∫ x in δ..g.T, r.timeEnergy x) ≤ 2*R+Θ+C
    linarith

end ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
end
end LSV
