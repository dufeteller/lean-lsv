import LSV.LocalizedStoppingL2Convergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Mean-square limits of continuous martingales preserve equality before an
actual stopping time. The limits at the random times are derived by optional
sampling from terminal mean-square convergence. -/
theorem continuous_martingale_limits_eq_before_stop
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X Y : ℕ→Icc (0:ℝ) d.T→Ω→ℝ) (J K : Icc (0:ℝ) d.T→Ω→ℝ)
    (hXM : ∀n,Martingale (X n) ℱ μ) (hYM : ∀n,Martingale (Y n) ℱ μ)
    (hJM : Martingale J ℱ μ) (hKM : Martingale K ℱ μ)
    (hXc : ∀n ω,Continuous (X n · ω)) (hYc : ∀n ω,Continuous (Y n · ω))
    (hJc : ∀ω,Continuous (J · ω)) (hKc : ∀ω,Continuous (K · ω))
    (hX2 : ∀n,MemLp (X n ⟨d.T,hT.le,le_rfl⟩) 2 μ)
    (hY2 : ∀n,MemLp (Y n ⟨d.T,hT.le,le_rfl⟩) 2 μ)
    (hJ2 : MemLp (J ⟨d.T,hT.le,le_rfl⟩) 2 μ)
    (hK2 : MemLp (K ⟨d.T,hT.le,le_rfl⟩) 2 μ)
    (hXl : Tendsto (fun n=>∫ω,(X n ⟨d.T,hT.le,le_rfl⟩ ω-J ⟨d.T,hT.le,le_rfl⟩ ω)^2 ∂μ) atTop (𝓝 0))
    (hYl : Tendsto (fun n=>∫ω,(Y n ⟨d.T,hT.le,le_rfl⟩ ω-K ⟨d.T,hT.le,le_rfl⟩ ω)^2 ∂μ) atTop (𝓝 0))
    (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))))
    (he : ∀ᵐω∂μ,∀n t,t≤τ ω→X n t ω=Y n t ω) :
    ∀ᵐω∂μ,∀t,t≤τ ω→J t ω=K t ω := by
  have het (t:Icc (0:ℝ) d.T) :
      (fun ω=>J (min (τ ω) t) ω)=ᵐ[μ](fun ω=>K (min (τ ω) t) ω) := by
    let σ:=fun ω=>min (τ ω) t
    have hσ : IsStoppingTime ℱ (fun ω=>(σ ω:WithTop (Icc (0:ℝ) d.T))) := by
      simpa only [σ,WithTop.coe_min] using hτ.min_const t
    have hx:=d.continuous_martingale_L2_limit_at_stop hT μ ℱ X J hXM hJM hXc hJc hX2 hJ2 hXl σ hσ
    have hy:=d.continuous_martingale_L2_limit_at_stop hT μ ℱ Y K hYM hKM hYc hKc hY2 hK2 hYl σ hσ
    have hxs n:MemLp (fun ω=>X n (σ ω) ω) 2 μ:=
      (d.continuous_martingale_stopping_square_le hT μ ℱ (X n) (hXM n) (hXc n) (hX2 n) σ hσ).1
    have hys n:MemLp (fun ω=>Y n (σ ω) ω) 2 μ:=
      (d.continuous_martingale_stopping_square_le hT μ ℱ (Y n) (hYM n) (hYc n) (hY2 n) σ hσ).1
    have hjs:MemLp (fun ω=>J (σ ω) ω) 2 μ:=
      (d.continuous_martingale_stopping_square_le hT μ ℱ J hJM hJc hJ2 σ hσ).1
    have hks:MemLp (fun ω=>K (σ ω) ω) 2 μ:=
      (d.continuous_martingale_stopping_square_le hT μ ℱ K hKM hKc hK2 σ hσ).1
    have hl:=L2_square_error_sub_tendsto μ (fun n ω=>X n (σ ω) ω)
      (fun n ω=>Y n (σ ω) ω) (fun ω=>J (σ ω) ω) (fun ω=>K (σ ω) ω)
      hxs hys hjs hks hx hy
    have hi (n:ℕ) :
        (∫ω,((X n (σ ω) ω-Y n (σ ω) ω)-(J (σ ω) ω-K (σ ω) ω))^2 ∂μ)=
        ∫ω,(J (σ ω) ω-K (σ ω) ω)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [he] with ω hω
      rw [hω n (σ ω) (min_le_left _ _),sub_self,zero_sub,neg_sq]
    simp only [hi] at hl
    have hz := tendsto_nhds_unique tendsto_const_nhds hl
    have hzero:=(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun _=>sq_nonneg _))
      (hjs.sub hks).integrable_sq).mp hz
    exact hzero.mono (fun _ h=>sub_eq_zero.mp (sq_eq_zero_iff.mp h))
  obtain ⟨S,hSc,hSd⟩:=TopologicalSpace.exists_countable_dense (Icc (0:ℝ) d.T)
  letI : Countable S:=hSc.to_subtype
  have hcommon : ∀ᵐω∂μ,∀t:S,J (min (τ ω) t.1) ω=K (min (τ ω) t.1) ω :=
    ae_all_iff.mpr (fun t=>het t.1)
  filter_upwards [hcommon] with ω hω
  have heq : EqOn (fun t=>J (min (τ ω) t) ω) (fun t=>K (min (τ ω) t) ω) S:=
    fun t ht=>hω ⟨t,ht⟩
  have hall:=heq.closure ((hJc ω).comp (continuous_const.min continuous_id))
    ((hKc ω).comp (continuous_const.min continuous_id))
  intro t ht
  simpa only [min_eq_right ht] using hall (hSd t)

end OriginalLSVCoefficientValues
end
end LSV
