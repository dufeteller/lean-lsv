import LSV.SelectedDensitySquareBudget
import LSV.EntropyVitali

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Strong L1 density convergence plus a DERIVED square budget gives
entropy L1 convergence for the entire sequence, without requiring density
a.e. convergence as a further hypothesis. -/
theorem entropy_vitali_from_strong_density {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (pn : ℕ → Ω → ℝ) (p : Ω → ℝ) (C : ℝ)
    (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (hpsq : ∀ n, Integrable (fun x => (pn n x)^2) μ)
    (hC : 0≤C) (hb : ∀ n, (∫ x, (pn n x)^2 ∂μ)≤C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0≤pn n x)
    (hL1 : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => p x*Real.log (p x)) μ ∧
      Tendsto (fun n => ∫ x, |pn n x*Real.log (pn n x)-p x*Real.log (p x)| ∂μ) atTop (𝓝 0) := by
  obtain ⟨ns,hns,hae⟩ := exists_subsequence_ae_of_L1 pn p hpn hp hL1
  have hfirst := entropy_vitali_L1 (μ:=μ) (fun n => pn (ns n)) p C
    (fun n => (hpn _).aestronglyMeasurable) (fun n => hpsq _) hC (fun n => hb _) (fun n => hpos _) hae
  refine ⟨hfirst.1,?_⟩
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨k,hk,hkae⟩ := exists_subsequence_ae_of_L1 (fun n => pn (f n)) p
    (fun n => hpn _) hp (hL1.comp hf)
  have hlast := entropy_vitali_L1 (μ:=μ) (fun n => pn (f (k n))) p C
    (fun n => (hpn _).aestronglyMeasurable) (fun n => hpsq _) hC (fun n => hb _) (fun n => hpos _) hkae
  exact ⟨k,hlast.2⟩
end
end LSV
