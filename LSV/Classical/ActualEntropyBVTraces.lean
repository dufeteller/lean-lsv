import LSV.ActualEntropyBVTraces
import LSV.Classical.ActualEntropyBV
import LSV.BVEntropyTerminalExtension

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- BV, the lower bound at EVERY interior time, and the finite terminal
trace are now derived for this SAME entropy and actual weak energy. -/
theorem actual_entropy_BV_terminal_trace (hg : g.SmoothFactorTimeProfile) :
    ∃ H : ℝ → ℝ, ∃ hT : ℝ,
      S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 g.T)] H ∧
      LocallyBoundedVariationOn H (Ioo 0 g.T) ∧
      (∀ t∈Ioo 0 g.T, ContinuousWithinAt H (Ici t) t) ∧
      (∀ t∈Ioo 0 g.T, -Real.log g.initial.Ly≤H t) ∧
      Tendsto H (𝓝[<] g.T) (𝓝 hT) ∧
      (∀ s∈Ioo 0 g.T, ∀ t∈Ioo 0 g.T, s≤t →
        H t-H s+((1-g.rhoStar)/8)*(∫ x in s..t, r.timeEnergy x)≤∫ x in s..t, S.limitEntropySource L x) ∧
      (∀ s∈Ioo 0 g.T,
        hT-H s+((1-g.rhoStar)/8)*(∫ x in s..g.T, r.timeEnergy x)≤∫ x in s..g.T, S.limitEntropySource L x) := by
  obtain ⟨H,he,hBV,hr,hi⟩ := r.actual_entropy_BV hg
  have hl : ∀ᵐ t ∂volume.restrict (Ioo 0 g.T), -Real.log g.initial.Ly≤S.limitConditionalEntropy L t :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self (S.actual_limit_entropy_lower L)
  have hlH : ∀ᵐ t ∂volume.restrict (Ioo 0 g.T), -Real.log g.initial.Ly≤H t := by
    filter_upwards [he,hl] with t ht hb
    rwa [← ht]
  have hlower : ∀ t∈Ioo 0 g.T, -Real.log g.initial.Ly≤H t :=
    fun t ht => right_continuous_lower_of_ae H 0 g.T _ t ht (hr t ht) hlH
  have hci : IntervalIntegrable r.correctedSource volume 0 g.T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le g.positive_T.le).mpr (r.correctedSource_integrable hg)
  have hsplit (s t : ℝ) (hs : 0<s) (hst : s≤t) (ht : t≤g.T) :
      (∫ x in s..t, r.correctedSource x)=
        (∫ x in s..t, S.limitEntropySource L x)-((1-g.rhoStar)/8)*(∫ x in s..t, r.timeEnergy x) := by
    unfold correctedSource
    rw [intervalIntegral.integral_sub
      (active_time_intervalIntegrable (S.actual_limit_entropy_source_integrable hg L) s t hs hst ht)
      ((active_time_intervalIntegrable r.timeEnergy_integrable s t hs hst ht).const_mul _),
      intervalIntegral.integral_const_mul]
  have hinc : ∀ s∈Ioo 0 g.T, ∀ t∈Ioo 0 g.T, s≤t → H t-H s≤∫ x in s..t, r.correctedSource x := by
    intro s hs t ht hst
    rw [hsplit s t hs.1 hst ht.2.le]
    linarith [hi s hs t ht hst]
  obtain ⟨hT,htlim,hterminal⟩ := entropy_terminal_finite_trace H r.correctedSource 0 g.T
    (-Real.log g.initial.Ly) g.positive_T hci hlower hinc
  refine ⟨H,hT,he,hBV,hr,hlower,htlim,hi,?_⟩
  intro s hs
  have hh := hterminal s hs
  rw [hsplit s g.T hs.1 hs.2.le le_rfl] at hh
  linarith
end ClassicalSelectedFiniteDensitySequence.DissipationRepresentative

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Main actual BV/traces instantiation. No BV representative, entropy
lower bound, integrability, trace, or energy inequality is an input.
This remains the existing smooth fixed-torus auxiliary construction. -/
theorem actual_entropy_BV_and_trace (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∃ r : S.DissipationRepresentative L, ∃ H : ℝ → ℝ, ∃ hT : ℝ,
      S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 g.T)] H ∧
      LocallyBoundedVariationOn H (Ioo 0 g.T) ∧
      (∀ t∈Ioo 0 g.T, ContinuousWithinAt H (Ici t) t) ∧
      (∀ t∈Ioo 0 g.T, -Real.log g.initial.Ly≤H t) ∧
      Tendsto H (𝓝[<] g.T) (𝓝 hT) ∧
      (∀ s∈Ioo 0 g.T, ∀ t∈Ioo 0 g.T, s≤t →
        H t-H s+((1-g.rhoStar)/8)*(∫ x in s..t, r.timeEnergy x)≤∫ x in s..t, S.limitEntropySource L x) ∧
      (∀ s∈Ioo 0 g.T,
        hT-H s+((1-g.rhoStar)/8)*(∫ x in s..g.T, r.timeEnergy x)≤∫ x in s..g.T, S.limitEntropySource L x) := by
  obtain ⟨r⟩ := S.actual_dissipation_representative_exists hg L
  obtain ⟨H,hT,h⟩ := r.actual_entropy_BV_terminal_trace hg
  exact ⟨r,H,hT,h⟩
end ClassicalSelectedFiniteDensitySequence
end
end LSV
