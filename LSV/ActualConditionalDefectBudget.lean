import LSV.ActualCalibratedRatioBudget
import LSV.IntegratedConditionalDefectBudget

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- Nonnegative K and both K powers for the SAME constructed density,
with the exact primitive Holder bound retained for the outer limit. -/
theorem actual_integrated_conditional_defect_budget
    (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B) :
    let P := g.limitAssociatedDensity L.density
    let V := g.limitAssociatedVariance
    let ν := volume.restrict (Icc 0 g.initial.Ly)
    let μ := activePriceMeasure g.T g.initial.Lx
    let K := fun tx => g.limitConditionalMoment L.density tx*
      Calibration.conditionalMoment (ν := ν) P (fun w => (V w)⁻¹) g.q tx-1
    let R := (∫ w, (V w)^(β*A)*P w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)^(1/A)*
      (∫ w, ((V w)⁻¹)^(β*B)*P w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)^(1/B)
    (∀ᵐ tx ∂μ, 0 ≤ K tx) ∧
    Integrable (fun tx => g.q tx*(1+K tx)^β) μ ∧
    Integrable (fun tx => g.q tx*(K tx)^β) μ ∧
    (∫ tx, g.q tx*(1+K tx)^β ∂μ) ≤ R ∧
    (∫ tx, g.q tx*(K tx)^β ∂μ) ≤ R := by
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
  exact integrated_conditional_defect_budget (g.limitAssociatedDensity L.density)
    g.limitAssociatedVariance g.q β A B hβ hAB hiP hp0 hpm hVm
    g.smooth_q.continuous.measurable (fun w => (g.coeff w.1.1).pV (w.1.2,w.2))
    g.active_q_positive (S.active_prescribed_marginal L.index L.strict_index L.density L.strong)
    hiPlus hiMinus
end SelectedFiniteDensitySequence
end
end LSV
