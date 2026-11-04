import LSV.LocalizedOptionalSamplingL1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Stopping a continuous integrable martingale at any stopping time on the
compact horizon preserves the martingale property. No `L²` or maximal-value
integrability hypothesis is needed, nor the usual conditions on the filtration. -/
theorem continuous_martingale_stopped
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M : Icc (0:ℝ) d.T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ ω, Continuous (M · ω))
    (τ : Ω → Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T)))) :
    Martingale (fun t ω => M (min t (τ ω)) ω) ℱ μ := by
  let I := Icc (0:ℝ) d.T
  letI : Nonempty I := ⟨⟨0, le_rfl, hT.le⟩⟩
  let N := fun t ω => M (min t (τ ω)) ω
  have hNt (t : I) : IsStoppingTime ℱ (fun ω => ((min t (τ ω)) : WithTop I)) := by
    simpa only [WithTop.coe_min] using (isStoppingTime_const ℱ t).min hτ
  have hNi (t : I) : Integrable (N t) μ :=
    (d.continuous_martingale_stoppingGrid_L1 hT μ ℱ M hM hc _ (hNt t)).1
  have hNa : StronglyAdapted ℱ N := by
    have hh := hM.stronglyAdapted.stoppedProcess hc hτ
    have he : stoppedProcess M (fun ω => (τ ω : WithTop I)) = N := by
      funext t ω
      unfold stoppedProcess
      rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top,
        WithTop.untop_coe]
    rwa [he] at hh
  refine ⟨hNa, ?_⟩
  intro s t hst
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hNi t)
    (fun _ _ _ => (hNi s).integrableOn) _ (hNa s).aestronglyMeasurable
  intro E hE _
  let A : Set Ω := {ω | s < τ ω}
  have hA : MeasurableSet[ℱ s] A := by
    have hh := (hτ s).compl
    have he : {ω | (τ ω : WithTop I) ≤ s}ᶜ = A := by
      ext ω
      simp only [A, mem_compl_iff, mem_setOf_eq, WithTop.coe_le_coe, not_le]
    rwa [he] at hh
  let σ := fun ω => max s (min t (τ ω))
  have hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop I)) := by
    simpa only [σ, WithTop.coe_max, WithTop.coe_min] using
      (isStoppingTime_const ℱ s).max (hNt t)
  have hσi : Integrable (fun ω => M (σ ω) ω) μ :=
    (d.continuous_martingale_stoppingGrid_L1 hT μ ℱ M hM hc σ hσ).1
  have heq : (∫ ω in E ∩ A, M (σ ω) ω ∂μ) = ∫ ω in E ∩ A, M s ω ∂μ := by
    have hh := d.continuous_martingale_stopped_condExp hT μ ℱ M hM hc σ hσ
    rw [integral_congr_ae (ae_restrict_of_ae hh), setIntegral_condExp
      hσ.measurableSpace_le (hM.integrable _)
      (hσ.le_measurableSpace_of_const_le
        (fun ω => WithTop.coe_le_coe.mpr (le_max_left _ _)) _ (hE.inter hA))]
    exact (hM.setIntegral_eq (show s ≤ (⟨d.T,hT.le,le_rfl⟩:I) from s.2.2)
      (hE.inter hA)).symm
  have hdiff : (fun ω => N t ω - N s ω) =
      A.indicator (fun ω => M (σ ω) ω - M s ω) := by
    funext ω
    by_cases hω : s < τ ω
    · have hsmin : s ≤ min t (τ ω) := le_min hst hω.le
      simp only [N, σ, A, indicator_apply, mem_setOf_eq, hω, if_true,
        min_eq_left hω.le, max_eq_right hsmin]
    · have hω' := le_of_not_gt hω
      simp only [N, σ, A, indicator_apply, mem_setOf_eq, hω, if_false,
        min_eq_right hω', min_eq_right (hω'.trans hst), sub_self]
  have hz : (∫ ω in E, N t ω - N s ω ∂μ) = 0 := by
    rw [hdiff, setIntegral_indicator (ℱ.le s _ hA),
      integral_sub hσi.integrableOn (hM.integrable s).integrableOn, heq, sub_self]
  rw [integral_sub (hNi t).integrableOn (hNi s).integrableOn] at hz
  exact (sub_eq_zero.mp hz).symm

end OriginalLSVCoefficientValues
end
end LSV
