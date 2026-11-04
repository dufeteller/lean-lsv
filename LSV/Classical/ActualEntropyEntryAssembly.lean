import LSV.ActualEntropyEntryAssembly
import LSV.Classical.ActualExponentialEntropyBV

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The SAME representative carries both the actual weak-gradient energy
inequality and the nonlinear BV entry estimate. No new representative,
weak energy bound, initial entropy bound or coercivity premise is supplied. -/
theorem actual_entropy_BV_energy_and_entry (hg : g.SmoothFactorTimeProfile)
    (hL : 1≤g.initial.Ly) (L : S.StrongDensityLimit) :
    ∃ r : S.DissipationRepresentative L, ∃ Q : ℝ, 0<Q ∧ ∃ H : ℝ → ℝ, ∃ hT : ℝ,
      S.limitConditionalEntropy L =ᵐ[volume.restrict (Ioo 0 g.T)] H ∧
      LocallyBoundedVariationOn H (Ioo 0 g.T) ∧
      (∀ t∈Ioo 0 g.T, ContinuousWithinAt H (Ici t) t) ∧
      (∀ t∈Ioo 0 g.T, -Real.log g.initial.Ly≤H t) ∧
      Tendsto H (𝓝[<] g.T) (𝓝 hT) ∧
      (∀ s∈Ioo 0 g.T, ∀ t∈Ioo 0 g.T, s≤t →
        H t-H s+((1-g.rhoStar)/8)*(∫ x in s..t, r.timeEnergy x)≤∫ x in s..t, S.limitEntropySource L x) ∧
      (∀ a b : ℝ, 0<a → a<b → b<g.T →
        H b≤(∫ x in a..b, S.exponentialEntryForcing L Q x)-
          1/2*Real.log (2*(((1-g.rhoStar)/8)/(4*Q))*(b-a))) ∧
      (∀ a b : ℝ, 0<a → a<b → b<g.T →
        ((1-g.rhoStar)/8)*(∫ x in b..g.T, r.timeEnergy x)≤
          (∫ x in a..b, S.exponentialEntryForcing L Q x)-
            1/2*Real.log (2*(((1-g.rhoStar)/8)/(4*Q))*(b-a))+
            Real.log g.initial.Ly+(∫ x in b..g.T, S.limitEntropySource L x)) := by
  obtain ⟨r,H,hT,he,hBV,hr,hl,ht,hi,hterminal⟩ := S.actual_entropy_BV_and_trace hg L
  obtain ⟨Q,hQ,G,heG,hBVG,hrG,hiG,hentry⟩ := S.actual_exponential_entropy_BV_entry hg hL L
  have heq : ∀ t∈Ioo 0 g.T, H t=G t :=
    right_continuous_representative_unique_on_open H G 0 g.T (he.symm.trans heG) hr hrG
  have hentryH (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : b<g.T) :
      H b≤(∫ x in a..b, S.exponentialEntryForcing L Q x)-
        1/2*Real.log (2*(((1-g.rhoStar)/8)/(4*Q))*(b-a)) := by
    rw [heq b ⟨ha.trans hab,hb⟩]
    exact hentry a b ha hab hb
  refine ⟨r,Q,hQ,H,hT,he,hBV,hr,hl,ht,hi,hentryH,?_⟩
  intro a b ha hab hb
  have hlT : -Real.log g.initial.Ly≤hT := by
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT g.positive_T] with t htx
    exact hl t htx
  have hbt : b∈Ioo 0 g.T := ⟨ha.trans hab,hb⟩
  have he1 := hterminal b hbt
  have he2 := hentryH a b ha hab hb
  linarith
end ClassicalSelectedFiniteDensitySequence
end
end LSV
