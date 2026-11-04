import LSV.LocalizedCompactLocalizingSequence
import LSV.LocalizedStoppedBracketDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- The terminal value of a compact stopping time is promoted to infinity.
This preserves the actual stopped path throughout the compact horizon. -/
def compactLocalizerLift {Ω ι:Type*} [LinearOrder ι] [OrderTop ι]
    (τ:Ω→ι) (ω:Ω):WithTop ι := if τ ω=⊤ then ⊤ else ↑(τ ω)

theorem compactLocalizerLift_monotone {ι:Type*} [LinearOrder ι] [OrderTop ι] :
    Monotone (fun u:ι=>if u=⊤ then (⊤:WithTop ι) else ↑u) := by
  intro u v huv
  by_cases hv:v=⊤
  · simp [hv]
  · have hu:u≠⊤:=by intro hu;apply hv;exact top_le_iff.mp (hu ▸ huv)
    simpa only [if_neg hu,if_neg hv,WithTop.coe_le_coe] using huv

namespace OriginalLSVCoefficientValues

theorem compactLocalizerLift_stoppingTime
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (τ:Ω→Icc (0:ℝ) d.T)
    (hτ:IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T)))) :
    IsStoppingTime ℱ (compactLocalizerLift τ) := by
  intro t
  by_cases ht:t=⊤
  · subst t
    have hm:@Measurable Ω (Icc (0:ℝ) d.T) (ℱ ⊤) inferInstance τ := by
      apply measurable_of_Iic
      intro u
      have hh:=ℱ.mono (show u≤⊤ from le_top) _ (hτ u)
      simpa only [preimage,mem_Iic,WithTop.coe_le_coe] using hh
    have he:{ω|compactLocalizerLift τ ω≤(↑(⊤:Icc (0:ℝ) d.T):WithTop (Icc (0:ℝ) d.T))}=
        {ω|τ ω<(⊤:Icc (0:ℝ) d.T)} := by
      ext ω
      by_cases h:τ ω=⊤
      · simp [compactLocalizerLift,h]
      · simp [compactLocalizerLift,h,lt_top_iff_ne_top]
    rw [he]
    exact measurableSet_lt hm measurable_const
  · have he:{ω|compactLocalizerLift τ ω≤(↑t:WithTop (Icc (0:ℝ) d.T))}=
        {ω|(τ ω:WithTop (Icc (0:ℝ) d.T))≤t} := by
      ext ω
      by_cases h:τ ω=⊤
      · simp [compactLocalizerLift,h,ht,top_le_iff]
      · simp [compactLocalizerLift,h]
    rw [he]
    exact hτ t

/-- An explicit exhausting compact stopping certificate yields Mathlib's
standard `Locally` predicate. Zero initial value is only needed almost
surely; no additional right-continuity or uniform-integrability hypothesis
is introduced. -/
theorem locally_martingale_of_compact_stops
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ)
    (hM0:∀ᵐω∂μ,M ⊥ ω=0)
    (σ:ℕ→Ω→Icc (0:ℝ) d.T)
    (hσ:∀n,IsStoppingTime ℱ (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T))))
    (hmono:∀ᵐω∂μ,Monotone (σ · ω))
    (hend:∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T)
    (hM:∀n,Martingale (fun t ω=>M (min t (σ n ω)) ω) ℱ μ) :
    ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ M μ := by
  let ρ:=fun n=>compactLocalizerLift (σ n)
  have hρ (n:ℕ):IsStoppingTime ℱ (ρ n):=d.compactLocalizerLift_stoppingTime hT ℱ (σ n) (hσ n)
  refine ⟨ρ,⟨⟨hρ,?_⟩,?_⟩,?_⟩
  · filter_upwards [hend] with ω hω
    obtain ⟨N,hN⟩:=hω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have he:σ n ω=⊤:=Subtype.ext (hN n hn)
    simp [ρ,compactLocalizerLift,he]
  · exact hmono.mono (fun ω hω=>compactLocalizerLift_monotone.comp hω)
  · intro n
    let E: Set Ω:={ω|((⊥:Icc (0:ℝ) d.T):WithTop (Icc (0:ℝ) d.T))<ρ n ω}
    have hE:MeasurableSet[ℱ ⊥] E := by
      simpa only [E,compl_setOf,not_le] using (hρ n ⊥).compl
    have he (t:Icc (0:ℝ) d.T) (ω:Ω):
        stoppedProcess (fun t=>E.indicator (M t)) (ρ n) t ω=
          E.indicator (fun ω=>M (min t (σ n ω)) ω) ω := by
      unfold stoppedProcess
      by_cases h:σ n ω=⊤
      · simp only [ρ,compactLocalizerLift,h,ite_true,min_eq_left le_top,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
        by_cases hEω:ω∈E
        · simp only [indicator_of_mem hEω]
          rw [h,min_eq_left le_top]
        · simp only [indicator_of_notMem hEω]
      · simp only [ρ,compactLocalizerLift,if_neg h,←WithTop.coe_min,
          WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
        rfl
    have ha:StronglyAdapted ℱ (stoppedProcess (fun t=>E.indicator (M t)) (ρ n)) := by
      intro t
      have hh:=((hM n).stronglyAdapted t).indicator (ℱ.mono bot_le _ hE)
      convert hh using 1
      funext ω
      exact he t ω
    apply (hM n).congr ha
    intro t
    filter_upwards [hM0] with ω hω
    rw [he]
    by_cases h:ω∈E
    · simp only [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      have hσ0:σ n ω=⊥ := by
        have hle:ρ n ω≤((⊥:Icc (0:ℝ) d.T):WithTop (Icc (0:ℝ) d.T)):=le_of_not_gt h
        by_cases htop:σ n ω=⊤
        · simp [ρ,compactLocalizerLift,htop] at hle
        · have hh:σ n ω≤(⊥:Icc (0:ℝ) d.T):=by
            simpa only [ρ,compactLocalizerLift,if_neg htop,WithTop.coe_le_coe] using hle
          exact bot_unique hh
      rw [hσ0,min_eq_right bot_le,hω]

end OriginalLSVCoefficientValues
end
end LSV
