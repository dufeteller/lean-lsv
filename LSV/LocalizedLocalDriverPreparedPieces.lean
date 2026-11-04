import LSV.LocalizedLocalDriverIntegralPieces

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The complete verified data of a finite local piece. The driver is the
actual stopped original martingale, and the bracket density is the actual
stopped density. This package retains the facts needed to prove compatibility. -/
structure LocalizedBracketIntegralPiece
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0:ℝ) d.T→Ω→ℝ) (F θ : ℝ→Ω→ℝ)
    (σ : Ω→Icc (0:ℝ) d.T) (B : Ω→C(Icc (0:ℝ) d.T,ℝ)) : Prop where
  driver_martingale : Martingale (fun t ω=>M (min t (σ ω)) ω) ℱ μ
  driver_memLp : ∀t,MemLp (fun ω=>M (min t (σ ω)) ω) 2 μ
  density_integrable : Integrable (fun w:Ω×ℝ=>d.stoppedBracketDensity θ σ w.2 w.1)
    (μ.prod (volume.restrict (Ioc 0 d.T)))
  driver_compensator : Martingale (fun t ω=>(M (min t (σ ω)) ω)^2-
    d.bracketDensityPrimitive (d.stoppedBracketDensity θ σ) t ω) ℱ μ
  measurable_integral : Measurable B
  integral_martingale : Martingale (fun t ω=>B ω t) ℱ μ
  integral_property : d.IsFiniteBracketEnergyItoIntegral hT μ ℱ
    (fun t ω=>M (min t (σ ω)) ω) (d.stoppedBracketDensity θ σ) F (fun t ω=>B ω t)
  integral_compensator : Martingale (fun t ω=>(B ω t)^2-
    (∫s in Ioc 0 t.1,(F s ω)^2*d.stoppedBracketDensity θ σ s ω)) ℱ μ

/-- Construct local pieces while retaining the actual stopped-driver and
bracket data, for the subsequent compatibility and gluing theorem. -/
theorem local_driver_exists_prepared_integral_pieces
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact ((0:ℝ) ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M A : Icc (0:ℝ) d.T → Ω → ℝ)
    (hMc : ∀ ω, Continuous (M · ω))
    (hM0 : ∀ ω, M ⟨0,le_rfl,hT.le⟩ ω = 0)
    (hAa : StronglyAdapted ℱ A) (hAc : ∀ ω, Continuous (A · ω))
    (hAm : ∀ ω, Monotone (A · ω)) (hA0 : ∀ ω, A ⟨0,le_rfl,hT.le⟩ ω = 0)
    (hM : ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ M μ)
    (hQ : ProbabilityTheory.Locally (fun X => Martingale X ℱ μ) ℱ
      (fun t ω => (M t ω)^2 - A t ω) μ)
    (U θ : Icc (0:ℝ) d.T → Ω → ℝ)
    (hU : IsStronglyProgressive ℱ U) (hθ : IsStronglyProgressive ℱ θ)
    (hn : ∀ t ω, 0 ≤ θ t ω)
    (hpath : ∀ᵐ ω ∂μ,
      IntegrableOn (fun s => d.progressiveRealExtension hT.le θ s ω) (Ioc 0 d.T) ∧
      IntegrableOn (fun s => (d.progressiveRealExtension hT.le U s ω)^2 *
        d.progressiveRealExtension hT.le θ s ω) (Ioc 0 d.T))
    (hAe : ∀ᵐ ω ∂μ, ∀ t, A t ω =
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le θ) t ω) :
    ∃ σ : ℕ → Ω → Icc (0:ℝ) d.T,
      (∀ n, IsStoppingTime (relativeCompletedFiltration μ ℱ)
        (fun ω => (σ n ω : WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ᵐ ω ∂μ, Monotone (σ · ω)) ∧
      (∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (σ n ω).1 = d.T) ∧
      ∀ n, ∃ B : Ω → C(Icc (0:ℝ) d.T,ℝ),
        d.LocalizedBracketIntegralPiece hT.le μ (relativeCompletedFiltration μ ℱ)
          M (d.progressiveRealExtension hT.le U) (d.progressiveRealExtension hT.le θ) (σ n) B := by
  let I := Icc (0:ℝ) d.T
  let 𝒢 := relativeCompletedFiltration μ ℱ
  let F := d.progressiveRealExtension hT.le U
  let θr := d.progressiveRealExtension hT.le θ
  have hFm : Measurable (fun w:ℝ×Ω => F w.1 w.2) :=
    d.progressiveRealExtension_measurable hT.le ℱ U hU
  have hθm : Measurable (fun w:ℝ×Ω => θr w.1 w.2) :=
    d.progressiveRealExtension_measurable hT.le ℱ θ hθ
  have hFθm : Measurable (fun w:ℝ×Ω => (F w.1 w.2)^2 * θr w.1 w.2) :=
    (hFm.pow_const 2).mul hθm
  obtain ⟨ρ,hρ,hρm,hρend,hρb,hρMQ⟩ := d.local_martingale_compensator_exists_L2_stops
    hT μ ℱ M A hMc hM0 hAa hAc hAm hA0 hM hQ
  obtain ⟨κ,hκ,hκm,hκend,hκb⟩ := d.progressive_exists_weighted_energy_stopping_times
    hT μ ℱ U θ hU hθ hn hpath
  have hρG (n:ℕ) : IsStoppingTime 𝒢 (fun ω => (ρ n ω : WithTop I)) :=
    fun t => le_relativeCompletedFiltration μ ℱ t _ (hρ n t)
  let σ := fun n ω => min (ρ n ω) (κ n ω)
  have hσ (n:ℕ) : IsStoppingTime 𝒢 (fun ω => (σ n ω : WithTop I)) := by
    simpa only [σ, WithTop.coe_min] using (hρG n).min (hκ n)
  have hσρ (n:ℕ) (ω:Ω) : σ n ω ≤ ρ n ω := min_le_left _ _
  have hσb (n:ℕ) (t:I) (ω:Ω) : 0 ≤ A (min t (σ n ω)) ω ∧
      A (min t (σ n ω)) ω ≤ (n+1:ℝ) := by
    have hh := hρb n (min t (σ n ω)) ω
    rwa [min_eq_left ((min_le_right t (σ n ω)).trans (hσρ n ω))] at hh
  refine ⟨σ,hσ,?_,?_,?_⟩
  · filter_upwards [hρm] with ω hω
    exact hω.min (hκm ω)
  · filter_upwards [hρend] with ω hω
    obtain ⟨N,hN⟩ := hω
    obtain ⟨K,hK⟩ := hκend ω
    refine ⟨max N K,fun n hnn => ?_⟩
    change min (ρ n ω).1 (κ n ω).1 = d.T
    rw [hN n ((le_max_left N K).trans hnn),hK n ((le_max_right N K).trans hnn),min_self]
  · intro n
    have he (t:I) (ω:Ω) : min (min t (σ n ω)) (ρ n ω) = min t (σ n ω) :=
      min_eq_left ((min_le_right _ _).trans (hσρ n ω))
    have hMs := d.continuous_martingale_stopped hT μ 𝒢 _
      (martingale_relativeCompleted μ ℱ _ (hρMQ n).1)
      (fun ω => (hMc ω).comp (continuous_id.min continuous_const)) (σ n) (hσ n)
    have hQs := d.continuous_martingale_stopped hT μ 𝒢 _
      (martingale_relativeCompleted μ ℱ _ (hρMQ n).2.1)
      (fun ω => (((hMc ω).comp (continuous_id.min continuous_const)).pow 2).sub
        ((hAc ω).comp (continuous_id.min continuous_const))) (σ n) (hσ n)
    simp only [he] at hMs hQs
    have hAs : StronglyAdapted 𝒢 (fun t ω => A (min t (σ n ω)) ω) := by
      have hAaG : StronglyAdapted 𝒢 A :=
        fun t => (hAa t).mono (le_relativeCompletedFiltration μ ℱ t)
      have hh := hAaG.stoppedProcess hAc (hσ n)
      convert hh using 1
      funext t ω
      unfold stoppedProcess
      rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have hM2 (t:I) : MemLp (fun ω => M (min t (σ n ω)) ω) 2 μ := by
      have hAi : Integrable (fun ω => A (min t (σ n ω)) ω) μ :=
        (integrable_const (n+1:ℝ)).mono' (((hAs t).mono (𝒢.le t)).aestronglyMeasurable)
          (ae_of_all _ (fun ω => by
            rw [Real.norm_of_nonneg (hσb n t ω).1]; exact (hσb n t ω).2))
      apply (memLp_two_iff_integrable_sq (hMs.integrable t).aestronglyMeasurable).mpr
      convert (hQs.integrable t).add hAi using 1
      funext ω; dsimp only [Pi.add_apply]; ring
    let θs := d.stoppedBracketDensity θr (σ n)
    have hσm := d.finite_stoppingTime_measurable 𝒢 (σ n) (hσ n)
    have hθsm : Measurable (fun w:ℝ×Ω => θs w.1 w.2) :=
      d.stoppedBracketDensity_measurable θr hθm (σ n) hσm
    have hθsn (s:ℝ) (ω:Ω) : 0 ≤ θs s ω := by
      exact indicator_nonneg (fun _ _ => hn _ _) _
    have hθsb : ∀ᵐ ω ∂μ, d.bracketDensityPrimitive θr (σ n ω) ω ≤ (n+1:ℝ) := by
      filter_upwards [hAe] with ω hω
      rw [← hω]
      have hh := hσb n (σ n ω) ω
      simpa only [min_self] using hh.2
    have hθsi := d.stoppedBracketDensity_integrable_of_energy_bound μ θr hθm
      (ae_of_all _ (fun _ => hn _ _)) (hpath.mono (fun _ h => h.1)) (σ n) hσm (n+1:ℝ) hθsb
    have hEb : ∀ᵐ ω ∂μ,
        d.bracketDensityPrimitive (fun s ω => (F s ω)^2 * θr s ω) (σ n ω) ω ≤ (n+1:ℝ) := by
      filter_upwards [hpath,hκb] with ω hp hb
      apply le_trans _ (hb n).2
      apply setIntegral_mono_set (hp.2.mono_set (Ioc_subset_Ioc le_rfl (κ n ω).2.2))
        (ae_of_all _ (fun _ => mul_nonneg (sq_nonneg _) (hn _ _)))
      exact ae_of_all _ (fun _ hs => ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)
    have hEs := d.stoppedBracketDensity_integrable_of_energy_bound μ
      (fun s ω => (F s ω)^2 * θr s ω) hFθm
      (ae_of_all _ (fun _ => mul_nonneg (sq_nonneg _) (hn _ _)))
      (hpath.mono (fun _ h => h.2)) (σ n) hσm (n+1:ℝ) hEb
    have hEi : Integrable (fun w:Ω×ℝ => (F w.2 w.1)^2 * θs w.2 w.1)
        (μ.prod (volume.restrict (Ioc 0 d.T))) := by
      convert hEs using 1
      funext w
      dsimp only [θs,stoppedBracketDensity]
      classical
      by_cases hw : w.2 ∈ Iic (σ n w.1).1
      · simp only [indicator_of_mem hw]
      · simp only [indicator_of_notMem hw, mul_zero]
    have hE := d.bracketEnergy_memLp_of_integrable_square μ θs F hθsm hFm
      (ae_of_all _ (fun w => hθsn w.2 w.1)) hEi
    let Qs := fun t ω => (M (min t (σ n ω)) ω)^2 - d.bracketDensityPrimitive θs t ω
    have hQe (t:I) : (fun ω => (M (min t (σ n ω)) ω)^2 - A (min t (σ n ω)) ω) =ᵐ[μ] Qs t := by
      filter_upwards [hAe] with ω hω
      dsimp only [Qs,θs]
      rw [d.stoppedBracketDensity_primitive, hω]
    have hQsm (t:I) : Measurable (Qs t) := by
      apply (((hMs.stronglyAdapted t).mono (𝒢.le t)).measurable.pow_const 2).sub
      exact (hθsm.stronglyMeasurable.integral_prod_left').measurable
    have hQsa : StronglyAdapted 𝒢 Qs := by
      have hh := stronglyAdapted_relativeCompleted_of_ae μ 𝒢 Qs hQsm
        (fun t => (hQs.stronglyAdapted t).aestronglyMeasurable.congr (hQe t))
      simpa only [𝒢,relativeCompletedFiltration_idempotent] using hh
    have hQactual : Martingale Qs 𝒢 μ := hQs.congr hQsa hQe
    have hUG : IsStronglyProgressive 𝒢 U := fun t =>
      (hU t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
    obtain ⟨B,hBm,hBM,hBI,hBQ,-⟩ := d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
      hT μ 𝒢 _ hMs θs hθsm hθsi (ae_of_all _ (fun w => hθsn w.2 w.1)) hQactual hM2
      (ae_of_all _ (fun ω => (hMc ω).comp (continuous_id.min continuous_const))) U hUG hE
    simp only [𝒢,relativeCompletedFiltration_idempotent] at hBM hBI hBQ
    exact ⟨B,⟨hMs,hM2,hθsi,hQactual,hBm,hBM,hBI,hBQ⟩⟩

end OriginalLSVCoefficientValues
end
end LSV
