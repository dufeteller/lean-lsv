import LSV.LocalizedLocalDriverCompatibility
import LSV.LocalizedAEContinuousGluing

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A continuous local martingale with absolutely continuous compensator and
an unbounded progressive integrand of almost surely finite weighted energy
has a constructed continuous local stochastic integral. All stopping times,
finite integrals, compatibility, and the gluing are conclusions. Every
actual stopped process is a true square-integrable integral with its actual
weighted quadratic compensator. No LSV law or superposition is assumed. -/
theorem local_driver_exists_continuous_integral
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
    ∃ B : Ω→C(Icc (0:ℝ) d.T,ℝ), Measurable B ∧
      StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) ∧
      ∃ σ : ℕ→Ω→Icc (0:ℝ) d.T,
        (∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
          (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T)))) ∧
        (∀ᵐω∂μ,Monotone (σ · ω)) ∧
        (∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T) ∧
        ∀n,Martingale (fun t ω=>B ω (min t (σ n ω))) (relativeCompletedFiltration μ ℱ) μ ∧
          d.IsFiniteBracketEnergyItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ)
            (fun t ω=>M (min t (σ n ω)) ω)
            (d.stoppedBracketDensity (d.progressiveRealExtension hT.le θ) (σ n))
            (d.progressiveRealExtension hT.le U) (fun t ω=>B ω (min t (σ n ω))) ∧
          Martingale (fun t ω=>(B ω (min t (σ n ω)))^2-
            (∫s in Ioc 0 t.1,(d.progressiveRealExtension hT.le U s ω)^2*
              d.stoppedBracketDensity (d.progressiveRealExtension hT.le θ) (σ n) s ω))
            (relativeCompletedFiltration μ ℱ) μ := by
  obtain ⟨σ,hσ,hσmono,hσend,hex⟩:=d.local_driver_exists_prepared_integral_pieces
    hT μ ℱ M A hMc hM0 hAa hAc hAm hA0 hM hQ U θ hU hθ hn hpath hAe
  choose Bn hBn using hex
  let 𝒢:=relativeCompletedFiltration μ ℱ
  have hUG:IsStronglyProgressive 𝒢 U:=fun t=>
    (hU t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hθm:=d.progressiveRealExtension_measurable hT.le ℱ θ hθ
  have hc : ∀ᵐω∂μ,∀n m,n≤m→∀t≤σ n ω,Bn n ω t=Bn m ω t := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    by_cases hnm:n≤m
    · exact ((hBn n).compatible (hT:=hT) (hBn m) hMc hUG hθm (fun _ _=>hn _ _)
        (hσ n) (hσ m) (hσmono.mono (fun _ h=>h hnm))).mono (fun _ h _=>h)
    · exact ae_of_all _ (fun _ h=>False.elim (hnm h))
  obtain ⟨B,hBm,hBa,hBe⟩:=exists_continuous_gluing_of_ae_exhausting_stops μ d.T hT.le 𝒢
    Bn (fun n=>(hBn n).integral_martingale.stronglyAdapted) σ hσend hc
  simp only [𝒢,relativeCompletedFiltration_idempotent] at hBa
  have hpost : ∀ᵐω∂μ,∀n t,σ n ω≤t→Bn n ω t=Bn n ω (σ n ω) :=
    ae_all_iff.mpr (fun n=>(hBn n).constant_after_stop (hT:=hT) (hσ n))
  have he : ∀ᵐω∂μ,∀n t,B ω (min t (σ n ω))=Bn n ω t := by
    filter_upwards [hBe,hpost] with ω hω hp
    intro n t
    rw [hω n (min t (σ n ω)) (min_le_right _ _)]
    by_cases ht:t≤σ n ω
    · rw [min_eq_left ht]
    · rw [min_eq_right (le_of_not_ge ht)]
      exact (hp n t (le_of_not_ge ht)).symm
  refine ⟨B,hBm,hBa,σ,hσ,hσmono,hσend,?_⟩
  intro n
  have hBs : StronglyAdapted 𝒢 (fun t ω=>B ω (min t (σ n ω))) := by
    have hh:=hBa.stoppedProcess (fun ω=>(B ω).continuous) (hσ n)
    convert hh using 1
    funext t ω
    unfold stoppedProcess
    rw [←WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  have hen (t:Icc (0:ℝ) d.T) : (fun ω=>Bn n ω t)=ᵐ[μ](fun ω=>B ω (min t (σ n ω))) :=
    he.mono (fun _ h=>(h n t).symm)
  refine ⟨(hBn n).integral_martingale.congr hBs hen,
    (hBn n).integral_property.congr_integral hen,?_⟩
  have hEa : StronglyAdapted 𝒢 (fun t ω=>∫s in Ioc 0 t.1,
      (d.progressiveRealExtension hT.le U s ω)^2*
        d.stoppedBracketDensity (d.progressiveRealExtension hT.le θ) (σ n) s ω) := by
    intro t
    convert ((hBn n).integral_martingale.stronglyAdapted t).pow 2 |>.sub
      ((hBn n).integral_compensator.stronglyAdapted t) using 1
    funext ω; dsimp only [Pi.sub_apply,Pi.pow_apply]; ring
  apply (hBn n).integral_compensator.congr (fun t=>(hBs t).pow 2 |>.sub (hEa t))
  intro t
  exact (hen t).mono (fun _ h=>by
    dsimp only at h
    dsimp only [Pi.sub_apply,Pi.pow_apply]
    rw [h])

end OriginalLSVCoefficientValues
end
end LSV
