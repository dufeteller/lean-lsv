import LSV.ScalarMomentErrorBounds
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem setIntegral_tendsto_of_norm_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n, Integrable (X n) μ) (hY : Integrable Y μ)
    (herr : Tendsto (fun n => ∫ ω, ‖X n ω-Y ω‖ ∂μ) atTop (𝓝 0))
    (s : Set Ω) :
    Tendsto (fun n => ∫ ω in s, X n ω ∂μ) atTop (𝓝 (∫ ω in s, Y ω ∂μ)) := by
  have hnorm : Tendsto (fun n => (∫ ω in s, X n ω ∂μ)-(∫ ω in s, Y ω ∂μ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) herr
    rw [← integral_sub (hX n).integrableOn hY.integrableOn]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral ((hX n).sub hY).norm (ae_of_all _ (fun _ => norm_nonneg _)))
  simpa using hnorm.add_const (∫ ω in s, Y ω ∂μ)

/-- Martingale identities survive timewise L1 convergence, provided the
limiting representative is adapted. Integrability is made explicit. -/
theorem martingale_of_L1_limit {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ℕ → ι → Ω → ℝ) (hX : ∀ n, Martingale (X n) ℱ μ)
    (Y : ι → Ω → ℝ) (hYa : StronglyAdapted ℱ Y) (hYi : ∀ t, Integrable (Y t) μ)
    (herr : ∀ t, Tendsto (fun n => ∫ ω, ‖X n t ω-Y t ω‖ ∂μ) atTop (𝓝 0)) :
    Martingale Y ℱ μ := by
  refine ⟨hYa,?_⟩
  intro s t hst
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hYi t)
    (fun _ _ _ => (hYi s).integrableOn) _ (hYa s).aestronglyMeasurable
  intro A hA hfin
  have hs := setIntegral_tendsto_of_norm_error μ (fun n => X n s) (Y s)
    (fun n => (hX n).integrable s) (hYi s) (herr s) A
  have ht := setIntegral_tendsto_of_norm_error μ (fun n => X n t) (Y t)
    (fun n => (hX n).integrable t) (hYi t) (herr t) A
  have he (n : ℕ) := (hX n).setIntegral_eq hst hA
  simp_rw [he] at hs
  exact tendsto_nhds_unique hs ht

theorem L2_limit_squares_L1 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n, MemLp (X n) 2 μ) (hY : MemLp Y 2 μ)
    (herr : Tendsto (fun n => ∫ ω, (X n ω-Y ω)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |(X n ω)^2-(Y ω)^2| ∂μ) atTop (𝓝 0) := by
  have hb (n : ℕ) := integral_abs_square_error μ (X n) Y (hX n) hY
    (∫ ω, (X n ω-Y ω)^2 ∂μ) (∫ ω, (Y ω)^2 ∂μ) le_rfl le_rfl
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) hb
  simpa only [Real.sqrt_zero,mul_zero,zero_mul,zero_add] using
    ((herr.sqrt.const_mul 2).mul_const (Real.sqrt (∫ ω, (Y ω)^2 ∂μ))).add herr

/-- The quadratic martingale passes to the same L2 limit as soon as its
compensators converge in L1. No fourth moment of the limit is assumed. -/
theorem martingale_square_compensator_of_limit {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X B : ℕ → ι → Ω → ℝ)
    (hX2 : ∀ n t, MemLp (X n t) 2 μ)
    (hB : ∀ n t, Integrable (B n t) μ)
    (hQ : ∀ n, Martingale (fun t ω => (X n t ω)^2-B n t ω) ℱ μ)
    (I : ι → Ω → ℝ) (hI : Martingale I ℱ μ) (hI2 : ∀ t, MemLp (I t) 2 μ)
    (b : ι → ℝ)
    (herr : ∀ t, Tendsto (fun n => ∫ ω, (X n t ω-I t ω)^2 ∂μ) atTop (𝓝 0))
    (hBlim : ∀ t, Tendsto (fun n => ∫ ω, |B n t ω-b t| ∂μ) atTop (𝓝 0)) :
    Martingale (fun t ω => (I t ω)^2-b t) ℱ μ := by
  apply martingale_of_L1_limit μ ℱ _ hQ _
    (fun t => ((hI.stronglyMeasurable t).pow 2).sub stronglyMeasurable_const)
    (fun t => (hI2 t).integrable_sq.sub (integrable_const _))
  intro t
  have hs := L2_limit_squares_L1 μ (fun n => X n t) (I t) (fun n => hX2 n t) (hI2 t) (herr t)
  have hb (n : ℕ) : (∫ ω, ‖((X n t ω)^2-B n t ω)-((I t ω)^2-b t)‖ ∂μ)≤
      (∫ ω, |(X n t ω)^2-(I t ω)^2| ∂μ)+(∫ ω, |B n t ω-b t| ∂μ) := by
    have hi1 : Integrable (fun ω => |(X n t ω)^2-(I t ω)^2|) μ :=
      ((hX2 n t).integrable_sq.sub (hI2 t).integrable_sq).abs
    have hi2 : Integrable (fun ω => |B n t ω-b t|) μ :=
      ((hB n t).sub (integrable_const (b t))).abs
    rw [← integral_add hi1 hi2]
    apply integral_mono (((hX2 n t).integrable_sq.sub (hB n t)).sub
      ((hI2 t).integrable_sq.sub (integrable_const _))).norm
      (((hX2 n t).integrable_sq.sub (hI2 t).integrable_sq).abs.add
        ((hB n t).sub (integrable_const _)).abs)
    intro ω
    change ‖((X n t ω)^2-B n t ω)-((I t ω)^2-b t)‖≤
      |(X n t ω)^2-(I t ω)^2|+|B n t ω-b t|
    have he : ((X n t ω)^2-B n t ω)-((I t ω)^2-b t)=
        ((X n t ω)^2-(I t ω)^2)-(B n t ω-b t) := by ring
    rw [Real.norm_eq_abs,he]
    exact abs_sub _ _
  exact squeeze_zero (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hb
    (by simpa only [zero_add] using hs.add (hBlim t))

end
end LSV
