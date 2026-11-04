import LSV.LocalizedStoppedBracketDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Localize the genuine weighted energy of a progressive integrand, without
assuming a finite expected bracket or a finite expected integrand energy.
The stopping times simultaneously control the two pathwise integrals. -/
theorem progressive_exists_weighted_energy_stopping_times
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U θ : Icc (0:ℝ) d.T → Ω → ℝ)
    (hU : IsStronglyProgressive ℱ U) (hθ : IsStronglyProgressive ℱ θ)
    (hn : ∀ t ω, 0 ≤ θ t ω)
    (hpath : ∀ᵐ ω ∂μ,
      IntegrableOn (fun s => d.progressiveRealExtension hT.le θ s ω) (Ioc 0 d.T) ∧
      IntegrableOn (fun s => (d.progressiveRealExtension hT.le U s ω)^2 *
        d.progressiveRealExtension hT.le θ s ω) (Ioc 0 d.T)) :
    ∃ σ : ℕ → Ω → Icc (0:ℝ) d.T,
      (∀ n, IsStoppingTime (relativeCompletedFiltration μ ℱ)
        (fun ω => (σ n ω : WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ ω, Monotone (σ · ω)) ∧
      (∀ ω, ∃ N : ℕ, ∀ n ≥ N, (σ n ω).1 = d.T) ∧
      (∀ᵐ ω ∂μ, ∀ n,
        (∫ s in Ioc 0 (σ n ω).1, d.progressiveRealExtension hT.le θ s ω) ≤ (n+1:ℝ) ∧
        (∫ s in Ioc 0 (σ n ω).1, (d.progressiveRealExtension hT.le U s ω)^2 *
          d.progressiveRealExtension hT.le θ s ω) ≤ (n+1:ℝ)) := by
  let V := fun t ω => Real.sqrt ((1 + (U t ω)^2) * θ t ω)
  have hV : IsStronglyProgressive ℱ V := by
    intro t
    exact Real.continuous_sqrt.comp_stronglyMeasurable
      ((stronglyMeasurable_const.add ((hU t).pow 2)).mul (hθ t))
  have he (s:ℝ) (ω:Ω) : (d.progressiveRealExtension hT.le V s ω)^2 =
      d.progressiveRealExtension hT.le θ s ω +
        (d.progressiveRealExtension hT.le U s ω)^2 * d.progressiveRealExtension hT.le θ s ω := by
    change (Real.sqrt ((1 + (U (scalarTimeClamp d.T hT.le s) ω)^2) *
      θ (scalarTimeClamp d.T hT.le s) ω))^2 = _
    rw [Real.sq_sqrt (mul_nonneg (by positivity) (hn _ _))]
    dsimp only [progressiveRealExtension]
    ring
  have hVp : ∀ᵐ ω ∂μ, IntegrableOn
      (fun s => (d.progressiveRealExtension hT.le V s ω)^2) (Ioc 0 d.T) := by
    filter_upwards [hpath] with ω hω
    convert hω.1.add hω.2 using 1
    funext s
    exact he s ω
  obtain ⟨σ, hσ, hσm, hσend, hb⟩ :=
    d.progressive_exists_energy_stopping_times hT μ ℱ V hV hVp
  refine ⟨σ, hσ, hσm, hσend, ?_⟩
  filter_upwards [hpath, hVp, hb] with ω hω hvω hbω
  intro n
  have hsub : Ioc 0 (σ n ω).1 ⊆ Ioc 0 d.T := Ioc_subset_Ioc le_rfl (σ n ω).2.2
  have hfirst : (∫ s in Ioc 0 (σ n ω).1, d.progressiveRealExtension hT.le θ s ω) ≤
      ∫ s in Ioc 0 (σ n ω).1, (d.progressiveRealExtension hT.le V s ω)^2 := by
    apply integral_mono (hω.1.mono_set hsub) (hvω.mono_set hsub)
    intro s
    dsimp only
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hn _ _))
  have hsecond : (∫ s in Ioc 0 (σ n ω).1, (d.progressiveRealExtension hT.le U s ω)^2 *
      d.progressiveRealExtension hT.le θ s ω) ≤
      ∫ s in Ioc 0 (σ n ω).1, (d.progressiveRealExtension hT.le V s ω)^2 := by
    apply integral_mono (hω.2.mono_set hsub) (hvω.mono_set hsub)
    intro s
    dsimp only
    rw [he]
    exact le_add_of_nonneg_left (hn _ _)
  exact ⟨hfirst.trans (hbω n), hsecond.trans (hbω n)⟩

/-- The converse weighted-energy conversion, without boundedness of the
integrand or bracket density. -/
theorem bracketEnergy_memLp_of_integrable_square
    (d : OriginalLSVCoefficientValues) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (θ F : ℝ → Ω → ℝ)
    (hθm : Measurable (fun w:ℝ×Ω => θ w.1 w.2))
    (hFm : Measurable (fun w:ℝ×Ω => F w.1 w.2))
    (hθn : ∀ᵐ w ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ w.2 w.1)
    (hi : Integrable (fun w:Ω×ℝ => (F w.2 w.1)^2 * θ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 d.T)))) :
    MemLp (fun w:Ω×ℝ => F w.2 w.1) 2 (d.bracketEnergyMeasure μ θ) := by
  have hm : Measurable (fun w:Ω×ℝ => ENNReal.ofReal (θ w.2 w.1)) :=
    (hθm.comp measurable_swap).ennreal_ofReal
  apply (memLp_two_iff_integrable_sq
    (hFm.comp measurable_swap).aestronglyMeasurable).mpr
  apply (integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
  apply hi.congr
  filter_upwards [hθn] with w hw
  simp only [ENNReal.toReal_ofReal hw, smul_eq_mul, mul_comm, Function.comp_apply, Prod.swap]

end OriginalLSVCoefficientValues
end
end LSV
