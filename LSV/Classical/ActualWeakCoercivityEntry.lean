import LSV.Classical.ActualEntropyBVTraces
import LSV.GlobalEnergyBV

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

theorem energy_nonnegative (hg : g.SmoothFactorTimeProfile) :
    0 ≤ᵐ[activeRectMeasure g.T g.initial.Lx g.initial.Ly] r.energy := by
  have hp := (S.actual_density_active_rect_L1 L).2.1
  filter_upwards [hp,S.limitCenteredPriceInverseDensity_nonnegative hg L] with w hpw hxw
  exact add_nonneg (div_nonneg (sq_nonneg _) hxw)
    (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpw)

theorem timeEnergy_nonnegative (hg : g.SmoothFactorTimeProfile) :
    0 ≤ᵐ[activeTimeMeasure g.T] r.timeEnergy := by
  have hh := Measure.ae_ae_of_ae_prod (r.energy_nonnegative hg)
  filter_upwards [hh] with t ht
  exact integral_nonneg_of_ae ht

/-- The weak-density coercivity can be used directly in the same BV
representative. The threshold premise is local in positive time, so the
lemma also supports the later local moment-budget branches. No uniform
coercivity of the finite Fourier cells is required. The premise is kept
explicit here and must be proved for the actual density in the final
uniform estimate. -/
theorem actual_BV_entry_from_weak_coercivity (hg : g.SmoothFactorTimeProfile) :
    ∃ H : ℝ → ℝ, ∃ hterminal : ℝ,
      S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 g.T)] H ∧
      LocallyBoundedVariationOn H (Ioo 0 g.T) ∧
      (∀ t ∈ Ioo 0 g.T, ContinuousWithinAt H (Ici t) t) ∧
      Tendsto H (𝓝[<] g.T) (𝓝 hterminal) ∧
      (∀ s ∈ Ioo 0 g.T, ∀ t ∈ Ioo 0 g.T, s ≤ t →
        H t-H s+((1-g.rhoStar)/8)*(∫ x in s..t, r.timeEnergy x) ≤
          ∫ x in s..t, S.limitEntropySource L x) ∧
      (∀ s ∈ Ioo 0 g.T,
        hterminal-H s+((1-g.rhoStar)/8)*(∫ x in s..g.T, r.timeEnergy x) ≤
          ∫ x in s..g.T, S.limitEntropySource L x) ∧
      ∀ a b Q : ℝ, 0 < a → a < b → b < g.T → 0 < Q →
        (∀ᵐ t ∂volume.restrict (Icc a b),
          Real.log 2 ≤ S.limitConditionalEntropy L t →
            Real.exp (2*S.limitConditionalEntropy L t) ≤ 4*Q*r.timeEnergy t) →
        H b ≤ (∫ x in a..b, |S.limitEntropySource L x|)+
          max (Real.log 2) (-1/2*Real.log (2*(((1-g.rhoStar)/8)/(4*Q))*(b-a))) := by
  obtain ⟨H,hterminal,he,hBV,hr,_,ht,hi,hend⟩ := r.actual_entropy_BV_terminal_trace hg
  refine ⟨H,hterminal,he,hBV,hr,ht,hi,hend,?_⟩
  intro a b Q ha hab hb hQ hcoercive
  have hsub : Icc a b ⊆ Ioo 0 g.T :=
    fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hsubtime : Icc a b ⊆ Ioc 0 g.T :=
    fun t ht => ⟨ha.trans_le ht.1,(ht.2.trans_lt hb).le⟩
  have hA0 : ∀ᵐ t, t ∈ Icc a b → 0 ≤ r.timeEnergy t := by
    apply (ae_restrict_iff' measurableSet_Icc).mp
    exact ae_restrict_of_ae_restrict_of_subset hsubtime (r.timeEnergy_nonnegative hg)
  have hcoerH : ∀ᵐ t, t ∈ Icc a b → Real.log 2 ≤ H t →
      Real.exp (2*H t) ≤ (4*Q)*r.timeEnergy t := by
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub he,hcoercive] with t het hct
    rwa [het] at hct
  have hsource := S.actual_limit_entropy_source_integrable hg L
  have hiabs : ∀ s ∈ Ioo 0 g.T, ∀ t ∈ Ioo 0 g.T, s ≤ t →
      H t-H s+((1-g.rhoStar)/8)*(∫ x in s..t, r.timeEnergy x) ≤
        ∫ x in s..t, |S.limitEntropySource L x| := by
    intro s hs t ht hst
    refine (hi s hs t ht hst).trans ?_
    exact intervalIntegral.integral_mono_on hst
      (active_time_intervalIntegrable hsource s t hs.1 hst ht.2.le)
      (active_time_intervalIntegrable hsource.abs s t hs.1 hst ht.2.le)
      (fun _ _ => le_abs_self _)
  exact global_entropy_BV_threshold_comparison H r.timeEnergy
    (fun x => |S.limitEntropySource L x|) 0 g.T a b ((1-g.rhoStar)/8) (4*Q)
    (Real.log 2) ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab
    (by linarith [g.rhoStar_lt_one]) (by positivity) hBV
    (active_time_intervalIntegrable r.timeEnergy_integrable a b ha hab.le hb.le)
    (active_time_intervalIntegrable hsource.abs a b ha hab.le hb.le)
    hA0 (ae_of_all _ (fun _ _ => abs_nonneg _)) hiabs hcoerH

end ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
end
end LSV
