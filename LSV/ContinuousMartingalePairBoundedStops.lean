import LSV.LocalizedBoundedUnitClockStops
import LSV.LocalizedLocalDriverConstruction

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A concrete common bounded localization for two continuous zero-started
martingales. No quadratic compensator, square moment or initial price moment
is needed to construct these stops. -/
theorem continuous_martingale_pair_common_bounded_stops
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Fin 2→Icc (0:ℝ) d.T→Ω→ℝ) (hM:∀i,Martingale (M i) ℱ μ)
    (hc:∀i u,Continuous (M i · u)) (h0:∀i u,M i ⊥ u=0) :
    ∃σ:ℕ→Ω→Icc (0:ℝ) d.T,
      (∀n,IsStoppingTime ℱ (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀u,Monotone (σ · u)) ∧ (∀u,∃N:ℕ,∀n≥N,σ n u=⊤) ∧
      (∀n i t u,‖M i (min t (σ n u)) u‖≤(n+1:ℝ)) ∧
      ∀n i,Martingale (fun t u=>M i (min t (σ n u)) u) ℱ μ := by
  let τ:=fun (n:ℕ) (i:Fin 2)=>continuousLevelStop (M i) (hc i) (n+1:ℝ)
  let σ:=fun (n:ℕ) (u:Ω)=>min (τ n 0 u) (τ n 1 u)
  have hτ (n:ℕ) (i:Fin 2) : IsStoppingTime ℱ
      (fun u=>(τ n i u:WithTop (Icc (0:ℝ) d.T))) :=
    continuousLevelStop_isStoppingTime ℱ (M i) (hc i) (hM i).stronglyAdapted (n+1:ℝ)
  have hσ (n:ℕ) : IsStoppingTime ℱ
      (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [σ,WithTop.coe_min] using (hτ n 0).min (hτ n 1)
  refine ⟨σ,hσ,?_,?_,?_,?_⟩
  · intro u m n hmn
    apply min_le_min
    · apply continuousLevelStop_monotone (M 0) (hc 0) u
      exact_mod_cast Nat.add_le_add_right hmn 1
    · apply continuousLevelStop_monotone (M 1) (hc 1) u
      exact_mod_cast Nat.add_le_add_right hmn 1
  · intro u
    obtain ⟨N,hN⟩:=continuousLevelStop_exhausts (M 0) (hc 0) u
    obtain ⟨K,hK⟩:=continuousLevelStop_exhausts (M 1) (hc 1) u
    refine ⟨max N K,fun n hn=>?_⟩
    dsimp only [σ,τ]
    rw [hN n ((le_max_left N K).trans hn),hK n ((le_max_right N K).trans hn),min_self]
  · intro n i t u
    have hi : σ n u≤τ n i u := by
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hb:=continuousLevelStop_bound (M i) (hc i) (n+1:ℝ) (by positivity) u
      (by rw [h0 i u,abs_zero]; positivity) (min t (σ n u))
    change |M i (min (min t (σ n u)) (τ n i u)) u|≤(n+1:ℝ) at hb
    rw [min_eq_left ((min_le_right t (σ n u)).trans hi)] at hb
    exact hb
  · intro n i
    exact d.continuous_martingale_stopped hT μ ℱ (M i) (hM i) (hc i) (σ n) (hσ n)

/-- The same construction for local martingales derives the preliminary
integrable localizers from `Locally`, then intersects them with the two
actual amplitude stops. Compensators are not inputs to this theorem. -/
theorem continuous_local_martingale_pair_common_bounded_stops
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Fin 2→Icc (0:ℝ) d.T→Ω→ℝ)
    (hM:∀i,ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ (M i) μ)
    (ha:∀i,StronglyAdapted ℱ (M i))
    (hc:∀i u,Continuous (M i · u)) (h0:∀i u,M i ⊥ u=0) :
    ∃σ:ℕ→Ω→Icc (0:ℝ) d.T,
      (∀n,IsStoppingTime ℱ (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ᵐu∂μ,Monotone (σ · u)) ∧ (∀ᵐu∂μ,∃N:ℕ,∀n≥N,σ n u=⊤) ∧
      (∀n i t u,‖M i (min t (σ n u)) u‖≤(n+1:ℝ)) ∧
      ∀n i,Martingale (fun t u=>M i (min t (σ n u)) u) ℱ μ := by
  obtain ⟨ρ,hρ,hρm,hρend,hρM⟩:=d.continuous_local_martingales_common_stops hT μ ℱ
    (M 0) (M 1) (hc 0) (hc 1) (h0 0) (h0 1) (hM 0) (hM 1)
  let τ:=fun (n:ℕ) (i:Fin 2)=>continuousLevelStop (M i) (hc i) (n+1:ℝ)
  let β:=fun (n:ℕ) (u:Ω)=>min (τ n 0 u) (τ n 1 u)
  let σ:=fun (n:ℕ) (u:Ω)=>min (ρ n u) (β n u)
  have hτ (n:ℕ) (i:Fin 2) : IsStoppingTime ℱ
      (fun u=>(τ n i u:WithTop (Icc (0:ℝ) d.T))) :=
    continuousLevelStop_isStoppingTime ℱ (M i) (hc i) (ha i) (n+1:ℝ)
  have hβ (n:ℕ) : IsStoppingTime ℱ (fun u=>(β n u:WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [β,WithTop.coe_min] using (hτ n 0).min (hτ n 1)
  have hσ (n:ℕ) : IsStoppingTime ℱ (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [σ,WithTop.coe_min] using (hρ n).min (hβ n)
  refine ⟨σ,hσ,?_,?_,?_,?_⟩
  · filter_upwards [hρm] with u hu
    intro m n hmn
    apply min_le_min (hu hmn)
    apply min_le_min
    · apply continuousLevelStop_monotone (M 0) (hc 0) u
      exact_mod_cast Nat.add_le_add_right hmn 1
    · apply continuousLevelStop_monotone (M 1) (hc 1) u
      exact_mod_cast Nat.add_le_add_right hmn 1
  · filter_upwards [hρend] with u hu
    obtain ⟨K,hK⟩:=hu
    obtain ⟨N,hN⟩:=continuousLevelStop_exhausts (M 0) (hc 0) u
    obtain ⟨J,hJ⟩:=continuousLevelStop_exhausts (M 1) (hc 1) u
    refine ⟨max K (max N J),fun n hn=>?_⟩
    have hr:ρ n u=⊤:=Subtype.ext (hK n ((le_max_left K (max N J)).trans hn))
    dsimp only [σ,β,τ]
    rw [hr,hN n ((le_max_left N J).trans ((le_max_right K (max N J)).trans hn)),
      hJ n ((le_max_right N J).trans ((le_max_right K (max N J)).trans hn)),min_self,min_self]
  · intro n i t u
    have hi : β n u≤τ n i u := by
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hle : min t (σ n u)≤τ n i u := (min_le_right _ _).trans ((min_le_right _ _).trans hi)
    have hb:=continuousLevelStop_bound (M i) (hc i) (n+1:ℝ) (by positivity) u
      (by rw [h0 i u,abs_zero]; positivity) (min t (σ n u))
    change |M i (min (min t (σ n u)) (τ n i u)) u|≤(n+1:ℝ) at hb
    rw [min_eq_left hle] at hb
    exact hb
  · intro n i
    have hi : Martingale (fun t u=>M i (min t (ρ n u)) u) ℱ μ := by
      fin_cases i
      · exact (hρM n).1
      · exact (hρM n).2
    have hh:=d.continuous_martingale_stopped hT μ ℱ _ hi
      (fun u=>(hc i u).comp (continuous_id.min continuous_const)) (β n) (hβ n)
    convert hh using 1
    funext t u
    congr 1
    dsimp only [σ]
    ac_rfl

end OriginalLSVCoefficientValues
end
end LSV
