import LSV.LocalizedAEContinuousGluing
import LSV.LocalizedLocalDriverCompatibility

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A continuous integral with its actual finite stopped integrals and
actual diagonal compensators, on an explicit common localizing sequence. -/
structure LocalBracketIntegralOnStops (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (F θ:ℝ→Ω→ℝ)
    (σ:ℕ→Ω→Icc (0:ℝ) d.T) (B:Ω→C(Icc (0:ℝ) d.T,ℝ)) : Prop where
  measurable_integral : Measurable B
  integral_adapted : StronglyAdapted ℱ (fun t ω=>B ω t)
  integral_martingale : ∀n,Martingale (fun t ω=>B ω (min t (σ n ω))) ℱ μ
  integral_property : ∀n,d.IsFiniteBracketEnergyItoIntegral hT μ ℱ
    (fun t ω=>M (min t (σ n ω)) ω) (d.stoppedBracketDensity θ (σ n)) F
    (fun t ω=>B ω (min t (σ n ω)))
  integral_compensator : ∀n,Martingale (fun t ω=>(B ω (min t (σ n ω)))^2-
    (∫s in Ioc 0 t.1,(F s ω)^2*d.stoppedBracketDensity θ (σ n) s ω)) ℱ μ

/-- Compatible finite pieces are glued, and their equality with the actual
stopped global integral holds simultaneously at every time and every index. -/
theorem prepared_integral_pieces_glue
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (hcomplete:relativeCompletedFiltration μ ℱ=ℱ)
    (M U:Icc (0:ℝ) d.T→Ω→ℝ) (θ:ℝ→Ω→ℝ)
    (hMc:∀ω,Continuous (M · ω)) (hU:IsStronglyProgressive ℱ U)
    (hθm:Measurable (fun w:ℝ×Ω=>θ w.1 w.2)) (hθn:∀s ω,0≤θ s ω)
    (σ:ℕ→Ω→Icc (0:ℝ) d.T)
    (hσ:∀n,IsStoppingTime ℱ (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T))))
    (hσmono:∀ᵐω∂μ,Monotone (σ · ω))
    (hσend:∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T)
    (Bn:ℕ→Ω→C(Icc (0:ℝ) d.T,ℝ))
    (hBn:∀n,d.LocalizedBracketIntegralPiece hT.le μ ℱ M
      (d.progressiveRealExtension hT.le U) θ (σ n) (Bn n)) :
    ∃B:Ω→C(Icc (0:ℝ) d.T,ℝ),
      d.LocalBracketIntegralOnStops hT.le μ ℱ M (d.progressiveRealExtension hT.le U) θ σ B ∧
      (∀ᵐω∂μ,∀n t,B ω (min t (σ n ω))=Bn n ω t) := by
  have hc:∀ᵐω∂μ,∀n m,n≤m→∀t≤σ n ω,Bn n ω t=Bn m ω t := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    by_cases hnm:n≤m
    · exact ((hBn n).compatible (hT:=hT) (hBn m) hMc hU hθm hθn
        (hσ n) (hσ m) (hσmono.mono (fun _ h=>h hnm))).mono (fun _ h _=>h)
    · exact ae_of_all _ (fun _ h=>False.elim (hnm h))
  obtain ⟨B,hBm,hBa,hBe⟩:=exists_continuous_gluing_of_ae_exhausting_stops μ d.T hT.le ℱ
    Bn (fun n=>(hBn n).integral_martingale.stronglyAdapted) σ hσend hc
  rw [hcomplete] at hBa
  have hpost:∀ᵐω∂μ,∀n t,σ n ω≤t→Bn n ω t=Bn n ω (σ n ω):=
    ae_all_iff.mpr (fun n=>(hBn n).constant_after_stop (hT:=hT) (hσ n))
  have he:∀ᵐω∂μ,∀n t,B ω (min t (σ n ω))=Bn n ω t := by
    filter_upwards [hBe,hpost] with ω hω hp
    intro n t
    rw [hω n (min t (σ n ω)) (min_le_right _ _)]
    by_cases ht:t≤σ n ω
    · rw [min_eq_left ht]
    · rw [min_eq_right (le_of_not_ge ht)]
      exact (hp n t (le_of_not_ge ht)).symm
  have hBs (n:ℕ):StronglyAdapted ℱ (fun t ω=>B ω (min t (σ n ω))) := by
    have hh:=hBa.stoppedProcess (fun ω=>(B ω).continuous) (hσ n)
    convert hh using 1
    funext t ω
    unfold stoppedProcess
    rw [←WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  have hen (n:ℕ) (t:Icc (0:ℝ) d.T):(fun ω=>Bn n ω t)=ᵐ[μ](fun ω=>B ω (min t (σ n ω))):=
    he.mono (fun _ h=>(h n t).symm)
  refine ⟨B,⟨hBm,hBa,?_,?_,?_⟩,he⟩
  · intro n
    exact (hBn n).integral_martingale.congr (hBs n) (hen n)
  · intro n
    exact (hBn n).integral_property.congr_integral (hen n)
  · intro n
    have hEa:StronglyAdapted ℱ (fun t ω=>∫s in Ioc 0 t.1,
        (d.progressiveRealExtension hT.le U s ω)^2*d.stoppedBracketDensity θ (σ n) s ω) := by
      intro t
      convert ((hBn n).integral_martingale.stronglyAdapted t).pow 2 |>.sub
        ((hBn n).integral_compensator.stronglyAdapted t) using 1
      funext ω;dsimp only [Pi.sub_apply,Pi.pow_apply];ring
    apply (hBn n).integral_compensator.congr (fun t=>(hBs n t).pow 2 |>.sub (hEa t))
    intro t
    exact (hen n t).mono (fun _ h=>by dsimp only at h;dsimp only [Pi.sub_apply,Pi.pow_apply];rw [h])

end OriginalLSVCoefficientValues
end
end LSV
