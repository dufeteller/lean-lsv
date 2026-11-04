import LSV.ActualPrimitiveHolderBudget
import LSV.IntegratedCalibratedRatioBudget

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- Both actual calibrated ratios obey the exact primitive Hölder budget.
All fields are computed from the SAME constructed density. -/
theorem actual_integrated_calibrated_ratio_budget
    (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B) :
    let P := g.limitAssociatedDensity L.density
    let V := g.limitAssociatedVariance
    let M := g.limitConditionalMoment L.density
    let μ := activeJointMeasure g.T g.initial.Lx g.initial.Ly
    let R := (∫ w, (V w)^(β*A)*P w ∂μ)^(1/A)*
      (∫ w, ((V w)⁻¹)^(β*B)*P w ∂μ)^(1/B)
    Integrable (fun w => (V w/M w.1)^β*P w) μ ∧
    Integrable (fun w => ((V w/M w.1)⁻¹)^β*P w) μ ∧
    (∫ w, (V w/M w.1)^β*P w ∂μ) ≤ R ∧
    (∫ w, ((V w/M w.1)⁻¹)^β*P w ∂μ) ≤ R := by
  have hiP := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly L.density
    (L1.integrable_coeFn L.density)
  have hp0 := active_cylinder_ae g.T g.initial.Lx g.initial.Ly
    (fun w => 0 ≤ L.density w) L.nonnegative
  have hiPlus := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _
    (S.continuous_weight_actual_density_integrable L (fun w => (g.timeV w)^(β*A))
      (hg.V.continuous.rpow_const (fun _ => Or.inr (mul_nonneg (by linarith) hAB.pos.le))))
  have hiMinus := active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _
    (S.continuous_weight_actual_density_integrable L (fun w => ((g.timeV w)⁻¹)^(β*B))
      ((hg.V.continuous.inv₀ (fun w => ((g.coeff w.1).pV w.2).ne')).rpow_const
        (fun _ => Or.inr (mul_nonneg (by linarith) hAB.symm.pos.le))))
  have hpm : Measurable (g.limitAssociatedDensity L.density) :=
    (Lp.stronglyMeasurable L.density).measurable.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hVm : Measurable g.limitAssociatedVariance := hg.V.continuous.measurable.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact integrated_calibrated_ratio_budget (g.limitAssociatedDensity L.density)
    g.limitAssociatedVariance g.q β A B hβ hAB hiP hp0 hpm hVm
    g.smooth_q.continuous.measurable (fun w => (g.coeff w.1.1).pV (w.1.2,w.2))
    g.active_q_positive (S.active_prescribed_marginal L.index L.strict_index L.density L.strong)
    hiPlus hiMinus
end SelectedFiniteDensitySequence
end
end LSV
