import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The probabilistic final step for the calibrated price: a genuine
supermartingale whose expectations are constant is a martingale. -/
theorem supermartingale_martingale_of_constant_expectation
    {ι Ω : Type*} [Preorder ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ι (inferInstance:MeasurableSpace Ω))
    (X : ι→Ω→ℝ) (hX : Supermartingale X ℱ μ)
    (hc : ∀s t,s≤t→(∫ω,X t ω ∂μ)=(∫ω,X s ω ∂μ)) :
    Martingale X ℱ μ := by
  refine ⟨hX.stronglyAdapted,?_⟩
  intro s t hst
  apply (integral_eq_iff_of_ae_le integrable_condExp (hX.integrable s) (hX.condExp_ae_le hst)).mp
  rw [integral_condExp (ℱ.le s)]
  exact hc s t hst

end
end LSV
