import LSV.ScalarMomentErrorBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Vanishing mean-square differences imply convergence in probability,
even when neither random variable has an integrable initial position. -/
theorem tendstoInMeasure_of_square_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hm : ∀ n,MemLp (fun ω => U n ω-X ω) 2 μ)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n,(∫ ω,(U n ω-X ω)^2 ∂μ)≤e n) :
    TendstoInMeasure μ U atTop X := by
  have hL1 (n) : (∫ ω,|U n ω-X ω| ∂μ)≤Real.sqrt (e n) := by
    have hh := integral_abs_mul_le_sqrt μ (fun ω => U n ω-X ω) (fun _ => 1)
      (hm n) (memLp_const 1)
    simp only [abs_one,mul_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at hh
    exact hh.trans (Real.sqrt_le_sqrt (hb n))
  have ht : Tendsto (fun n => ∫ ω,|U n ω-X ω| ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) hL1
      (by simpa only [Real.sqrt_zero,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp he)
  have hn (n) : eLpNorm (U n-X) 1 μ=ENNReal.ofReal (∫ ω,|U n ω-X ω| ∂μ) := by
    have hi := (hm n).integrable (by norm_num)
    change eLpNorm (fun ω => U n ω-X ω) 1 μ=_
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    rfl
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1:ENNReal)≠0)
  simp_rw [hn]
  simpa only [Function.comp_def,ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht

/-- A mean-square limit of measurable functions of the same input is
itself a measurable function of that input, up to a null set. Only the
errors, not the individual variables, are assumed square integrable. -/
theorem exists_measurable_factor_of_square_error {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Ω → E)
    (F : ℕ → E → ℝ) (hF : ∀ n,Measurable (F n)) (X : Ω → ℝ)
    (hm : ∀ n,MemLp (fun ω => F n (I ω)-X ω) 2 μ)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n,(∫ ω,(F n (I ω)-X ω)^2 ∂μ)≤e n) :
    ∃ f : E → ℝ,Measurable f ∧ X=ᵐ[μ](f ∘ I) := by
  obtain ⟨σ,hσ,hσe⟩ :=
    (tendstoInMeasure_of_square_error μ (fun n ω => F n (I ω)) X hm e he hb).exists_seq_tendsto_ae
  refine ⟨fun u => limUnder atTop (fun n => F (σ n) u),
    (StronglyMeasurable.limUnder (fun n => (hF (σ n)).stronglyMeasurable)).measurable,?_⟩
  filter_upwards [hσe] with ω hω
  exact hω.limUnder_eq.symm

end
end LSV
