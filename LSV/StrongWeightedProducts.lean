import LSV.MixedFluxConvergence

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A common a.e. density subsequence is obtained from strong L1 before
applying the already verified unbounded-weight theorem. -/
theorem weighted_products_subsequence_from_L1
    (pn hn : ℕ → Ω → ℝ) (p h : Ω → ℝ) (s C : ℝ)
    (hs : 1 < s) (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (hhn : ∀ n, AEStronglyMeasurable (hn n) μ) (hh : AEStronglyMeasurable h μ)
    (hpp : ∀ n, ∀ᵐ x ∂μ, 0 ≤ pn n x)
    (hhae : ∀ᵐ x ∂μ, Tendsto (fun n => hn n x) atTop (𝓝 (h x)))
    (hpm : ∀ n, Integrable (fun x => |hn n x|^s*pn n x) μ)
    (hbound : ∀ n, (∫ x, |hn n x|^s*pn n x ∂μ) ≤ C)
    (hpt : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => h x*p x) μ ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun n => ∫ x, |hn (ns n) x*pn (ns n) x-h x*p x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨ns,hns,hpa⟩ := exists_subsequence_ae_of_L1 pn p hpn hp hpt
  obtain ⟨hi,ht⟩ := weighted_products_L1 (fun n => pn (ns n)) (fun n => hn (ns n)) p h s C
    hs (fun n => hpn (ns n)) hp (fun n => hhn (ns n)) hh (fun n => hpp (ns n)) hpa
    (hhae.mono (fun x hx => hx.comp hns.tendsto_atTop))
    (fun n => hpm (ns n)) (fun n => hbound (ns n)) (hpt.comp hns.tendsto_atTop)
  exact ⟨hi,ns,hns,ht⟩

/-- Entire-sequence strong L1 convergence for unbounded multipliers. Only
coefficient a.e. convergence is supplied; density a.e. convergence is NOT
an additional input. The moment exponent is exactly the supplied s>1. -/
theorem weighted_products_from_strong_L1
    (pn hn : ℕ → Ω → ℝ) (p h : Ω → ℝ) (s C : ℝ)
    (hs : 1 < s) (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (hhn : ∀ n, AEStronglyMeasurable (hn n) μ) (hh : AEStronglyMeasurable h μ)
    (hpp : ∀ n, ∀ᵐ x ∂μ, 0 ≤ pn n x)
    (hhae : ∀ᵐ x ∂μ, Tendsto (fun n => hn n x) atTop (𝓝 (h x)))
    (hpm : ∀ n, Integrable (fun x => |hn n x|^s*pn n x) μ)
    (hbound : ∀ n, (∫ x, |hn n x|^s*pn n x ∂μ) ≤ C)
    (hpt : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => h x*p x) μ ∧
      (∀ n, Integrable (fun x => hn n x*pn n x) μ) ∧
      Tendsto (fun n => ∫ x, |hn n x*pn n x-h x*p x| ∂μ) atTop (𝓝 0) := by
  have hi := (weighted_products_subsequence_from_L1 pn hn p h s C hs hpn hp hhn hh hpp hhae hpm hbound hpt).1
  refine ⟨hi,(fun n => integrable_weighted_of_moment (pn n) (hn n) s hs (hpn n) (hhn n) (hpp n) (hpm n)),?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨-,ms,hms,ht⟩ := weighted_products_subsequence_from_L1
    (fun n => pn (ns n)) (fun n => hn (ns n)) p h s C hs
    (fun n => hpn (ns n)) hp (fun n => hhn (ns n)) hh (fun n => hpp (ns n))
    (hhae.mono (fun x hx => hx.comp hns))
    (fun n => hpm (ns n)) (fun n => hbound (ns n)) (hpt.comp hns)
  exact ⟨ms,ht⟩
end
end LSV
