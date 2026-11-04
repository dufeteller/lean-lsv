import LSV.LocalizedOptionalSamplingL1
import LSV.LocalizedVariableBracketIsometry

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Optional sampling is an actual `L²` contraction for continuous
martingales; it is derived from the verified conditional sampling identity. -/
theorem continuous_martingale_stopping_square_le
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0:ℝ) d.T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ ω, Continuous (M · ω))
    (hM2 : MemLp (M ⟨d.T,hT.le,le_rfl⟩) 2 μ)
    (τ : Ω → Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T)))) :
    MemLp (fun ω => M (τ ω) ω) 2 μ ∧
      (∫ ω, (M (τ ω) ω)^2 ∂μ) ≤ ∫ ω, (M ⟨d.T,hT.le,le_rfl⟩ ω)^2 ∂μ := by
  have he := d.continuous_martingale_stopped_condExp hT μ ℱ M hM hc τ hτ
  have hce : MemLp (μ[M ⟨d.T,hT.le,le_rfl⟩ | hτ.measurableSpace]) 2 μ :=
    MemLp.condExp (m:=hτ.measurableSpace) (by norm_num) hM2
  refine ⟨(memLp_congr_ae he).2 hce, ?_⟩
  have hi : Integrable (fun ω => ‖M ⟨d.T,hT.le,le_rfl⟩ ω‖^(2:ℝ)) μ := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hM2.integrable_sq
  have hh := integral_norm_condExp_rpow_le (m:=hτ.measurableSpace)
    (by norm_num : (1:ℝ) ≤ 2) hi
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at hh
  rw [integral_congr_ae (he.mono (fun _ h => congrArg (fun x:ℝ => x^2) h))]
  exact hh

/-- Terminal mean-square convergence of continuous martingales persists at
every bounded stopping time, using the same stopping time and probability
space. -/
theorem continuous_martingale_L2_limit_at_stop
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : ℕ → Icc (0:ℝ) d.T → Ω → ℝ) (Y : Icc (0:ℝ) d.T → Ω → ℝ)
    (hX : ∀ n, Martingale (X n) ℱ μ) (hY : Martingale Y ℱ μ)
    (hXc : ∀ n ω, Continuous (X n · ω)) (hYc : ∀ ω, Continuous (Y · ω))
    (hX2 : ∀ n, MemLp (X n ⟨d.T,hT.le,le_rfl⟩) 2 μ)
    (hY2 : MemLp (Y ⟨d.T,hT.le,le_rfl⟩) 2 μ)
    (he : Tendsto (fun n => ∫ ω,
      (X n ⟨d.T,hT.le,le_rfl⟩ ω - Y ⟨d.T,hT.le,le_rfl⟩ ω)^2 ∂μ) atTop (𝓝 0))
    (τ : Ω → Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T)))) :
    Tendsto (fun n => ∫ ω, (X n (τ ω) ω - Y (τ ω) ω)^2 ∂μ) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ he
  intro n
  exact (d.continuous_martingale_stopping_square_le hT μ ℱ
    (fun t ω => X n t ω - Y t ω) ((hX n).sub hY)
    (fun ω => (hXc n ω).sub (hYc ω)) ((hX2 n).sub hY2) τ hτ).2

end OriginalLSVCoefficientValues
end
end LSV
