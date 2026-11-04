import LSV.LocalizedFourthMomentPartitionBound
import LSV.LocalizedBoundedUnitClockStops
import LSV.LocalizedUnitClockRemoval
import LSV.L2FourthMomentLimit
import LSV.FiniteHorizonBrownian

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The fourth-moment budget is derived from the continuous unit-clock
martingale identities. Genuine level stopping times are constructed, bounded
partition estimates are applied, and the localizers are removed in L².
Neither a fourth moment nor a Gaussian increment law is assumed. -/
theorem continuous_unit_clock_fourth_moments
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀ω,Continuous (M · ω)) (h0:M ⊥=ᵐ[μ]0)
    (hQ:Martingale (fun t ω=>(M t ω)^2-t.1) ℱ μ) :
    (∀t,MemLp (M t) 2 μ) ∧
    ∀s t:Icc (0:ℝ) d.T,s≤t→Integrable (fun ω=>(M t ω-M s ω)^4) μ ∧
      (∫ω,(M t ω-M s ω)^4 ∂μ)≤8*(t.1-s.1)^2 := by
  let Z:=initialZeroVersion M
  have hZc:=initialZeroVersion_continuous M hc
  have hZ0:=initialZeroVersion_initial M
  have hZM:=initialZeroVersion_martingale μ ℱ M hM h0
  have hZQ:=initialZeroVersion_unit_clock μ ℱ M hM.stronglyAdapted h0 hQ
  have hZe:=initialZeroVersion_ae_eq μ M h0
  obtain ⟨σ,hσ,hσm,hσe,hσb,hσM,hσQ⟩:=d.continuous_unit_clock_level_stops hT μ ℱ Z hZM hZc hZ0 hZQ
  let S:=fun n t ω=>Z (min t (σ n ω)) ω
  have hS2 (n t):MemLp (S n t) 2 μ:=MemLp.of_bound
    (hσM n |>.integrable t).aestronglyMeasurable (n+1:ℝ)
    (ae_of_all _ (fun ω=>by rw [Real.norm_eq_abs];exact hσb n t ω))
  have hσe':∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T := ae_of_all _ (fun ω=>by
    obtain ⟨N,hN⟩:=hσe ω
    exact ⟨N,fun n hn=>by rw [hN n hn];rfl⟩)
  obtain ⟨-,hZ2,-,hL⟩:=d.unit_clock_remove_localizers hT μ ℱ Z hZM.stronglyAdapted hZc
    (ae_of_all _ hZ0) σ hσ (ae_of_all _ hσm) hσe' hσM hS2 hσQ
  have hM2 (t):MemLp (M t) 2 μ:=(hZ2 t).ae_eq (hZe.mono (fun _ h=>h t))
  refine ⟨hM2,fun s t hst=>?_⟩
  have hfour (n):Integrable (fun ω=>(S n t ω-S n s ω)^4) μ ∧
      (∫ω,(S n t ω-S n s ω)^4 ∂μ)≤8*(t.1-s.1)^2 := by
    apply bounded_continuous_martingale_fourth_bound d.T μ ℱ (S n)
      (fun u ω=>(min u (σ n ω)).1) (hσM n) (hσQ n) ?_
      (ae_of_all _ (fun ω=>(hZc ω).comp (continuous_id.min continuous_const)))
      (n+1:ℝ) (by positivity) (ae_of_all _ (fun ω u=>hσb n u ω)) s t hst
    intro u v huv
    exact ae_of_all _ (fun ω=>by
      change min v.1 (σ n ω).1-min u.1 (σ n ω).1≤v.1-u.1
      by_cases hvs:v.1≤(σ n ω).1
      · rw [min_eq_left hvs,min_eq_left ((show u.1≤v.1 from huv).trans hvs)]
      · rw [min_eq_right (le_of_not_ge hvs)]
        by_cases hus:u.1≤(σ n ω).1
        · rw [min_eq_left hus]
          linarith
        · rw [min_eq_right (le_of_not_ge hus),sub_self]
          exact sub_nonneg.mpr huv)
  have hLsub:=L2_limit_sub μ (fun n=>S n t) (fun n=>S n s) (Z t) (Z s)
    (fun n=>hS2 n t) (fun n=>hS2 n s) (hZ2 t) (hZ2 s) (hL t) (hL s)
  have hh:=fourth_budget_of_L2_limit μ (fun n ω=>S n t ω-S n s ω)
    (fun ω=>Z t ω-Z s ω) (fun n=>(hS2 n t).sub (hS2 n s)) ((hZ2 t).sub (hZ2 s))
    (fun n=>(hfour n).1) (8*(t.1-s.1)^2) (fun n=>(hfour n).2) hLsub
  have he:(fun ω=>(Z t ω-Z s ω)^4)=ᵐ[μ](fun ω=>(M t ω-M s ω)^4):=
    hZe.mono (fun _ h=>by dsimp only [Z];rw [h t,h s])
  exact ⟨hh.1.congr he, (integral_congr_ae he).symm ▸ hh.2⟩

/-- Lévy's characterization for the continuous unit-clock martingales
constructed here. Gaussianity and independence from the whole past are
conclusions; the auxiliary fourth-moment estimate is proved above. -/
theorem finiteHorizonBrownian_of_continuous_unit_clock
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀ω,Continuous (M · ω)) (h0:M ⊥=ᵐ[μ]0)
    (hQ:Martingale (fun t ω=>(M t ω)^2-t.1) ℱ μ) :
    FiniteHorizonBrownian d.T hT.le μ ℱ M := by
  obtain ⟨hM2,h4⟩:=d.continuous_unit_clock_fourth_moments hT μ ℱ M hM hc h0 hQ
  exact finiteHorizonBrownian_of_unit_bracket_fourth d.T hT.le μ ℱ M hM
    (ae_of_all _ hc) h0 hQ hM2 8 (by norm_num) h4

end OriginalLSVCoefficientValues
end
end LSV
