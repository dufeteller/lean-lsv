import LSV.PlanarEulerGeneratorDefect

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- The cumulative weak consistency budget on a fixed horizon. -/
def planarEulerGeneratorBudget (K T B₂ B₃ h : ℝ) : ℝ :=
  T*(12*B₃*Real.exp (K*(Real.sqrt T+1/2))*Real.sqrt h+B₂*K^2*h/2)

theorem planarEulerGeneratorBudget_tendsto (K T B₂ B₃ : ℝ)
    (h : ℕ→ℝ) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => planarEulerGeneratorBudget K T B₂ B₃ (h n)) atTop (𝓝 0) := by
  have hc : Continuous (fun h : ℝ => planarEulerGeneratorBudget K T B₂ B₃ h) := by
    unfold planarEulerGeneratorBudget
    fun_prop
  simpa [planarEulerGeneratorBudget,Function.comp_def] using hc.continuousAt.tendsto.comp hh

namespace PlanarCoefficientField

/-- Pointwise summation of actual one-step weak errors. The bound is uniform
in the entire state history, hence needs no initial state moment. -/
theorem eulerStep_generator_defect_sum (d : PlanarCoefficientField)
    (ε K T h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h) (hT : h≤T)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (B₂ B₃ : ℝ) (hB₂ : ∀z,‖iteratedFDeriv ℝ 2 φ z‖≤B₂)
    (hB₃ : ∀z,‖iteratedFDeriv ℝ 3 φ z‖≤B₃)
    (n : ℕ) (hnT : (n:ℝ)*h≤T) (z : ℕ→ℝ×ℝ) :
    |∑ k∈Finset.range n,((∫y,φ y ∂(d.eulerStep ((k:ℝ)*h) h).kernel (z k))-φ (z k)-
      planarCellIntegral (d.generator φ) ((k:ℝ)*h) h (z k))| ≤
      planarEulerGeneratorBudget K T B₂ B₃ h := by
  let E := 12*B₃*Real.exp (K*(Real.sqrt T+1/2))*Real.sqrt h+B₂*K^2*h/2
  have hB₂0 : 0≤B₂ := (norm_nonneg _).trans (hB₂ (0,0))
  have hB₃0 : 0≤B₃ := (norm_nonneg _).trans (hB₃ (0,0))
  have hE : 0≤E := by dsimp [E]; positivity
  calc _ ≤ ∑k∈Finset.range n,|(∫y,φ y ∂(d.eulerStep ((k:ℝ)*h) h).kernel (z k))-φ (z k)-
      planarCellIntegral (d.generator φ) ((k:ℝ)*h) h (z k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_k∈Finset.range n,h*E := Finset.sum_le_sum (fun k _ =>
      d.eulerStep_generator_defect ε K T ((k:ℝ)*h) h hε hK hh hT
        (hbd.filter_mono ae_restrict_le) (hbc.filter_mono ae_restrict_le)
        (hell.filter_mono ae_restrict_le) φ hφ hcφ B₂ B₃ hB₂ hB₃ (z k))
    _ = ((n:ℝ)*h)*E := by simp [mul_assoc]
    _ ≤ T*E := mul_le_mul_of_nonneg_right hnT hE

/-- For every smooth compact test, its consistency constants are constructed
from compact support. No Taylor estimate is left as a hypothesis. -/
theorem euler_compact_test_generator_budget (d : PlanarCoefficientField)
    (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    ∃ B : ℝ, 0≤B ∧ ∀h,0<h→h≤T→∀n : ℕ,(n:ℝ)*h≤T→∀z : ℕ→ℝ×ℝ,
      |∑ k∈Finset.range n,((∫y,φ y ∂(d.eulerStep ((k:ℝ)*h) h).kernel (z k))-φ (z k)-
        planarCellIntegral (d.generator φ) ((k:ℝ)*h) h (z k))| ≤
        planarEulerGeneratorBudget K T B B h := by
  obtain ⟨B,hB,hjets⟩ := hcφ.exists_bound_iteratedFDeriv hφ 3
  exact ⟨B,hB,fun h hh hT n hnT z => d.eulerStep_generator_defect_sum
    ε K T h hε hK hh hT hbd hbc hell φ hφ hcφ B B
      (hjets 2 (by omega)) (hjets 3 le_rfl) n hnT z⟩

/-- Any bounded observation can weight the actual summed remainder. This
estimate also applies to a past observation under the constructed Euler law. -/
theorem eulerStep_generator_weighted_error (d : PlanarCoefficientField)
    (ε K T h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h) (hT : h≤T)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (B₂ B₃ : ℝ) (hB₂ : ∀z,‖iteratedFDeriv ℝ 2 φ z‖≤B₂)
    (hB₃ : ∀z,‖iteratedFDeriv ℝ 3 φ z‖≤B₃)
    (n : ℕ) (hnT : (n:ℝ)*h≤T)
    (P : ProbabilityMeasure (ℕ→ℝ×ℝ)) (F : (ℕ→ℝ×ℝ)→ℝ)
    (D : ℝ) (hD : ∀z,|F z|≤D) :
    |∫z,F z*(∑ k∈Finset.range n,((∫y,φ y ∂(d.eulerStep ((k:ℝ)*h) h).kernel (z k))-φ (z k)-
      planarCellIntegral (d.generator φ) ((k:ℝ)*h) h (z k))) ∂(P:Measure (ℕ→ℝ×ℝ))| ≤
      D*planarEulerGeneratorBudget K T B₂ B₃ h := by
  have hD0 : 0≤D := (abs_nonneg _).trans (hD (fun _ => (0,0)))
  have hb (z : ℕ→ℝ×ℝ) := d.eulerStep_generator_defect_sum ε K T h hε hK hh hT
    hbd hbc hell φ hφ hcφ B₂ B₃ hB₂ hB₃ n hnT z
  have hh' := norm_integral_le_of_norm_le (integrable_const
    (D*planarEulerGeneratorBudget K T B₂ B₃ h) (μ:=(P:Measure (ℕ→ℝ×ℝ))))
    (ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hD z) (hb z) (abs_nonneg _) hD0))
  simpa only [Real.norm_eq_abs,integral_const,probReal_univ,one_smul] using hh'

end PlanarCoefficientField
end
end LSV
