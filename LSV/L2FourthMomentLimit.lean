import LSV.L1MartingaleLimit
import LSV.ScalarWeakSquareBudget

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A common fourth-moment budget survives mean-square convergence.
The a.e. extraction and Fatou argument are proved in the square-budget lemma. -/
theorem fourth_budget_of_L2_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n, MemLp (X n) 2 μ) (hY : MemLp Y 2 μ)
    (h4 : ∀ n, Integrable (fun ω => (X n ω)^4) μ)
    (C : ℝ) (hb : ∀ n, (∫ ω,(X n ω)^4 ∂μ)≤C)
    (hc : Tendsto (fun n => ∫ ω,(X n ω-Y ω)^2 ∂μ) atTop (𝓝 0)) :
    Integrable (fun ω => (Y ω)^4) μ ∧ (∫ ω,(Y ω)^4 ∂μ)≤C := by
  have hh := square_budget_of_strong_L1 μ (fun n ω => (X n ω)^2)
    (fun ω => (Y ω)^2) C (fun n => (hX n).integrable_sq) hY.integrable_sq
    (fun n => by simpa only [← pow_mul] using h4 n)
    (fun n => by simpa only [← pow_mul] using hb n)
    (L2_limit_squares_L1 μ X Y hX hY hc)
  simpa only [← pow_mul] using hh

/-- Timewise mean-square convergence also holds for every increment. -/
theorem L2_limit_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : ℕ → Ω → ℝ) (U V : Ω → ℝ)
    (hX : ∀ n,MemLp (X n) 2 μ) (hY : ∀ n,MemLp (Y n) 2 μ)
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (hcX : Tendsto (fun n => ∫ ω,(X n ω-U ω)^2 ∂μ) atTop (𝓝 0))
    (hcY : Tendsto (fun n => ∫ ω,(Y n ω-V ω)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω,((X n ω-Y n ω)-(U ω-V ω))^2 ∂μ) atTop (𝓝 0) := by
  have hb (n : ℕ) : (∫ ω,((X n ω-Y n ω)-(U ω-V ω))^2 ∂μ)≤
      2*(∫ ω,(X n ω-U ω)^2 ∂μ)+2*(∫ ω,(Y n ω-V ω)^2 ∂μ) := by
    have hiX : Integrable (fun ω => (X n ω-U ω)^2) μ := ((hX n).sub hU).integrable_sq
    have hiY : Integrable (fun ω => (Y n ω-V ω)^2) μ := ((hY n).sub hV).integrable_sq
    have he := integral_mono_ae (((hX n).sub (hY n)).sub (hU.sub hV)).integrable_sq
      ((hiX.const_mul 2).add (hiY.const_mul 2)) (ae_of_all _ (fun ω => show
        ((X n ω-Y n ω)-(U ω-V ω))^2≤2*(X n ω-U ω)^2+2*(Y n ω-V ω)^2 by
          nlinarith [sq_nonneg ((X n ω-U ω)+(Y n ω-V ω))]))
    change (∫ ω,((X n ω-Y n ω)-(U ω-V ω))^2 ∂μ)≤
      ∫ ω,2*(X n ω-U ω)^2+2*(Y n ω-V ω)^2 ∂μ at he
    rw [integral_add (hiX.const_mul 2) (hiY.const_mul 2),integral_const_mul,integral_const_mul] at he
    exact he
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hb
    (by simpa using (hcX.const_mul 2).add (hcY.const_mul 2))

end
end LSV
