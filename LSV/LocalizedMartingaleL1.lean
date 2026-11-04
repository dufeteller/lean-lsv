import LSV.L1MartingaleLimit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- L1 convergence in scalar integral form is convergence of the actual L1
classes. This is used to obtain adaptation, not to assume it. -/
theorem tendsto_toL1_of_norm_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀n,Integrable (X n) μ) (hY : Integrable Y μ)
    (he : Tendsto (fun n=>∫ω,‖X n ω-Y ω‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>(hX n).toL1 (X n)) atTop (𝓝 (hY.toL1 Y)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hid (n : ℕ) : dist ((hX n).toL1 (X n)) (hY.toL1 Y)=∫ω,‖X n ω-Y ω‖ ∂μ := by
    rw [dist_eq_norm,← Integrable.toL1_sub]
    rw [Integrable.norm_toL1_eq_lintegral_norm]
    exact (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun ω=>norm_nonneg (X n ω-Y ω)))
      ((hX n).sub hY).norm.aestronglyMeasurable).symm
  simpa only [hid] using he

/-- L1 limits of martingales have an adapted martingale representative.
The representative is constructed by conditional expectation; no adaptation
of the input limit is required. -/
theorem martingale_representative_of_L1_limit {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ℕ → ι → Ω → ℝ) (hX : ∀n,Martingale (X n) ℱ μ)
    (Y : ι → Ω → ℝ) (hY : ∀t,Integrable (Y t) μ)
    (he : ∀t,Tendsto (fun n=>∫ω,‖X n t ω-Y t ω‖ ∂μ) atTop (𝓝 0)) :
    ∃I : ι → Ω → ℝ,Martingale I ℱ μ ∧ (∀t,I t=ᵐ[μ] Y t) ∧
      (∀t,Tendsto (fun n=>∫ω,‖X n t ω-I t ω‖ ∂μ) atTop (𝓝 0)) := by
  let I:=fun t=>condExp (ℱ t) μ (Y t)
  have ha (t : ι) : AEStronglyMeasurable[ℱ t] (Y t) μ := by
    have hl:=tendsto_toL1_of_norm_error μ (fun n=>X n t) (Y t)
      (fun n=>(hX n).integrable t) (hY t) (he t)
    have hc:=isClosed_aestronglyMeasurable (F:=ℝ) (p:=1) (μ:=μ) (ℱ.le t)
    have hmem : ∀n,AEStronglyMeasurable[ℱ t] (((hX n).integrable t).toL1 (X n t)) μ := by
      intro n
      exact (hX n).stronglyMeasurable t |>.aestronglyMeasurable |>.congr
        ((hX n).integrable t).coeFn_toL1.symm
    have hy : AEStronglyMeasurable[ℱ t] ((hY t).toL1 (Y t)) μ :=
      hc.mem_of_tendsto hl (Eventually.of_forall hmem)
    exact hy.congr (hY t).coeFn_toL1
  have hae (t : ι) : I t=ᵐ[μ] Y t:=condExp_of_aestronglyMeasurable' (ℱ.le t) (ha t) (hY t)
  have heI (t : ι) : Tendsto (fun n=>∫ω,‖X n t ω-I t ω‖ ∂μ) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∫ω,‖X n t ω-I t ω‖ ∂μ)=∫ω,‖X n t ω-Y t ω‖ ∂μ :=
      integral_congr_ae ((hae t).mono (fun _ h=>by dsimp only; rw [h]))
    simpa only [heq] using he t
  exact ⟨I,martingale_of_L1_limit μ ℱ X hX I (fun _=>stronglyMeasurable_condExp)
    (fun _=>integrable_condExp) heI,hae,heI⟩

end
end LSV
