import LSV.WeakEntropyLimit

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Strong L1 convergence survives restriction, even when the reference
measure is infinite. No new subsequence or almost-everywhere convergence
is needed. -/
theorem strong_L1_tendsto_mono_measure {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} (hμ : μ≤ν) (fn : ℕ→Ω→ℝ) (f : Ω→ℝ)
    (hfn : ∀ n,Integrable (fn n) ν) (hf : Integrable f ν)
    (ht : Tendsto (fun n=>∫ x,|fn n x-f x| ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,|fn n x-f x| ∂μ) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>integral_nonneg (fun _=>abs_nonneg _)) _ ht
  intro n
  exact integral_mono_measure hμ (ae_of_all _ (fun _=>abs_nonneg _)) ((hfn n).sub hf).abs

end
end LSV
