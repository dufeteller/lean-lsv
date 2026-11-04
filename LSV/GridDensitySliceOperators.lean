import LSV.PeriodicConvolutionApproximation

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem finiteCellStep_parameter_measurable {N : ℕ} (τ : ℝ) (U : Fin N → ℝ × ℝ → ℝ)
    (hU : ∀ i, Measurable (U i)) :
    Measurable (fun w : ℝ × (ℝ × ℝ) => finiteCellStep τ (fun i => U i w.2) w.1) := by
  unfold finiteCellStep
  apply Finset.measurable_sum
  intro i _
  have hset : MeasurableSet {w : ℝ × (ℝ × ℝ) | w.1 ∈ gridTimeCell τ i} :=
    measurableSet_Ioc.preimage measurable_fst
  exact (hU i |>.comp measurable_snd).piecewise hset measurable_const

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- A fixed zero-preserving spatial operator acts on the same actual time
cells. Only continuity in the spatial variable is needed, since there are
finitely many actual input slices; no operator compactness is assumed. -/
theorem gridDensity_sliceOperator_measurable (s : g.FiniteFourierTrajectory m κ)
    (F : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (hF0 : F (fun _ => 0)=(fun _ => 0))
    (hF : ∀ p, Continuous p → Continuous (F p)) :
    Measurable (fun w : ℝ × (ℝ × ℝ) => F (s.gridDensity w.1) w.2) := by
  have he (w : ℝ × (ℝ × ℝ)) : F (s.gridDensity w.1) w.2=
      finiteCellStep g.tau (fun i => F (s.D i.succ).p w.2) w.1 :=
    s.gridDensity_functional (fun p => F p w.2) (congrFun hF0 w.2) w.1
  simp_rw [he]
  exact finiteCellStep_parameter_measurable g.tau _ (fun i => (hF _ (s.D i.succ).sp.continuous).measurable)

theorem gridDensity_sliceOperator_integrable (s : g.FiniteFourierTrajectory m κ)
    (F : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (hF0 : F (fun _ => 0)=(fun _ => 0))
    (hF : ∀ p, Continuous p → Continuous (F p)) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => F (s.gridDensity w.1) w.2)
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
  let K : (ℝ × ℝ → ℝ) → ℝ := fun p => rectIntegral g.initial.Lx g.initial.Ly (fun x y => |F p (x,y)|)
  have hK : K (fun _ => 0)=0 := by simp [K,hF0,rectIntegral]
  apply (integrable_prod_iff (s.gridDensity_sliceOperator_measurable F hF0 hF).aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ (fun t => continuous_rect_integrable _ _
      (fun x y => F (s.gridDensity t) (x,y)) (hF _ (s.gridDensity_smooth_slice t).continuous))
  · apply (s.gridDensity_functional_integrable K hK).congr
    apply ae_of_all
    intro t
    change K (s.gridDensity t)=(∫ z, ‖F (s.gridDensity t) z‖ ∂rectangleMeasure g.initial.Lx g.initial.Ly)
    simp only [Real.norm_eq_abs]
    exact rectIntegral_eq_product_integral g.initial.Lx g.initial.Ly _
      (hF _ (s.gridDensity_smooth_slice t).continuous).abs

/-- The full product-measure L1 integral of the spatially transformed
density is exactly the weighted finite sum over the original slices. -/
theorem gridDensity_sliceOperator_L1 (s : g.FiniteFourierTrajectory m κ)
    (F : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (hF0 : F (fun _ => 0)=(fun _ => 0))
    (hF : ∀ p, Continuous p → Continuous (F p)) :
    (∫ w : ℝ × (ℝ × ℝ), |F (s.gridDensity w.1) w.2|
      ∂(volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=
      ∑ i : Fin N, g.tau*rectIntegral g.initial.Lx g.initial.Ly
        (fun x y => |F (s.D i.succ).p (x,y)|) := by
  let K : (ℝ × ℝ → ℝ) → ℝ := fun p => rectIntegral g.initial.Lx g.initial.Ly (fun x y => |F p (x,y)|)
  have hK : K (fun _ => 0)=0 := by simp [K,hF0,rectIntegral]
  rw [integral_prod _ (s.gridDensity_sliceOperator_integrable F hF0 hF).abs]
  have he (t : ℝ) : (∫ z, |F (s.gridDensity t) z| ∂rectangleMeasure g.initial.Lx g.initial.Ly)=K (s.gridDensity t) :=
    (rectIntegral_eq_product_integral _ _ _ (hF _ (s.gridDensity_smooth_slice t).continuous).abs).symm
  simp_rw [he]
  exact s.gridDensity_functional_integral K hK
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
