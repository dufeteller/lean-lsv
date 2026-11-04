import LSV.LocalizedOptionalExpectation
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Finite upper-grid sampling converges in `L¹` for every continuous
martingale on the compact horizon. Uniform integrability follows from the
terminal conditional expectations; no integrable running maximum is assumed. -/
theorem continuous_martingale_stoppingGrid_L1
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0:ℝ) d.T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ ω, Continuous (M · ω))
    (τ : Ω → Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T)))) :
    Integrable (fun ω => M (τ ω) ω) μ ∧
      Tendsto (fun n => eLpNorm
        ((fun ω => M (d.stoppingGridUpper hT τ n ω) ω) -
          (fun ω => M (τ ω) ω)) 1 μ) atTop (𝓝 0) := by
  let I := Icc (0:ℝ) d.T
  letI : Nonempty I := ⟨⟨0, le_rfl, hT.le⟩⟩
  let σ (n : ℕ) := fun ω => (d.stoppingGridUpper hT τ n ω : WithTop I)
  have hσ (n : ℕ) : IsStoppingTime ℱ (σ n) :=
    d.stoppingGridUpper_isStoppingTime hT ℱ τ hτ n
  have he (n : ℕ) :
      (fun ω => M (d.stoppingGridUpper hT τ n ω) ω) =ᵐ[μ]
        μ[M ⟨d.T, hT.le, le_rfl⟩ | (hσ n).measurableSpace] := by
    have hh := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (n := (⟨d.T, hT.le, le_rfl⟩ : I)) (hσ n) (fun ω => WithTop.coe_le_coe.mpr
        (d.stoppingGridUpper hT τ n ω).2.2)
      (d.stoppingGridUpper_countable_range hT τ n)
    have hv : stoppedValue M (σ n) =
        (fun ω => M (d.stoppingGridUpper hT τ n ω) ω) := by
      funext ω
      unfold stoppedValue σ
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [hv] at hh
    exact hh
  have hui : UniformIntegrable
      (fun n ω => M (d.stoppingGridUpper hT τ n ω) ω) 1 μ :=
    ((hM.integrable ⟨d.T, hT.le, le_rfl⟩).uniformIntegrable_condExp
      (fun n => (hσ n).measurableSpace_le)).ae_eq (fun n => (he n).symm)
  have hlim : ∀ᵐ ω ∂μ, Tendsto
      (fun n => M (d.stoppingGridUpper hT τ n ω) ω) atTop (𝓝 (M (τ ω) ω)) :=
    ae_of_all _ (fun ω => (hc ω).continuousAt.tendsto.comp
      (d.stoppingGridUpper_tendsto hT τ ω))
  have hi := hui.integrable_of_ae_tendsto hlim
  exact ⟨hi, tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    hui.aestronglyMeasurable (memLp_one_iff_integrable.mpr hi) hui.1 hlim⟩

/-- Optional sampling at a bounded stopping time, with merely integrable
terminal value. The conditional identity is obtained from finite grids and
their actual `L¹` convergence. -/
theorem continuous_martingale_stopped_condExp
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0:ℝ) d.T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ ω, Continuous (M · ω))
    (τ : Ω → Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T)))) :
    (fun ω => M (τ ω) ω) =ᵐ[μ]
      μ[M ⟨d.T, hT.le, le_rfl⟩ | hτ.measurableSpace] := by
  letI : Nonempty (Icc (0:ℝ) d.T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  obtain ⟨hi, hlim⟩ := d.continuous_martingale_stoppingGrid_L1 hT μ ℱ M hM hc τ hτ
  have hm : Measurable[hτ.measurableSpace] (fun ω => M (τ ω) ω) := by
    have hh := measurable_stoppedValue
      (hM.stronglyAdapted.isStronglyProgressive_of_continuous hc) hτ
    have heval : stoppedValue M (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T))) =
        (fun ω => M (τ ω) ω) := by
      funext ω
      unfold stoppedValue
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [heval] at hh
    exact hh
  apply ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le
    (hM.integrable _) (fun _ _ _ => hi.integrableOn) _ hm.aestronglyMeasurable
  intro E hE _
  have he (n : ℕ) : (∫ ω in E, M (d.stoppingGridUpper hT τ n ω) ω ∂μ) =
      ∫ ω in E, M ⟨d.T, hT.le, le_rfl⟩ ω ∂μ := by
    have hs := d.stoppingGridUpper_isStoppingTime hT ℱ τ hτ n
    have hh := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (n := (⟨d.T, hT.le, le_rfl⟩ : Icc (0:ℝ) d.T)) hs
      (fun ω => WithTop.coe_le_coe.mpr (d.stoppingGridUpper hT τ n ω).2.2)
      (d.stoppingGridUpper_countable_range hT τ n)
    have heq : (fun ω => M (d.stoppingGridUpper hT τ n ω) ω) =ᵐ[μ]
        μ[M ⟨d.T, hT.le, le_rfl⟩ | hs.measurableSpace] := by
      have hv : stoppedValue M (fun ω =>
          (d.stoppingGridUpper hT τ n ω : WithTop (Icc (0:ℝ) d.T))) =
          (fun ω => M (d.stoppingGridUpper hT τ n ω) ω) := by
        funext ω
        unfold stoppedValue
        rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      rw [hv] at hh
      exact hh
    rw [integral_congr_ae (ae_restrict_of_ae heq), setIntegral_condExp
      hs.measurableSpace_le (hM.integrable _) (hτ.measurableSpace_mono hs
        (fun ω => WithTop.coe_le_coe.mpr (d.stoppingGridUpper_ge hT τ n ω)) E hE)]
  have his (n : ℕ) : Integrable (fun ω => M (d.stoppingGridUpper hT τ n ω) ω) μ :=
    (d.continuous_martingale_stoppingGrid_L1 hT μ ℱ M hM hc _
      (d.stoppingGridUpper_isStoppingTime hT ℱ τ hτ n)).1
  have hl := tendsto_setIntegral_of_L1' (fun ω => M (τ ω) ω)
    (Eventually.of_forall his) hlim E
  exact tendsto_nhds_unique hl (by simpa only [he] using tendsto_const_nhds)

end OriginalLSVCoefficientValues
end
end LSV
