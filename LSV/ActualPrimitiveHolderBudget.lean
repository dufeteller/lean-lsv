import LSV.ActualConditionalPowerMoments
import LSV.PrimitiveVarianceHolderBudget

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- M3's primitive exponents, applied to the actual constructed density.
The fixed-torus integrability is derived from the construction; the bound
retains the primitive integrals for subsequent uniform outer estimates. -/
theorem actual_primitive_variance_holder_budget
    (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B) :
    Integrable (fun tx => g.q tx*(
      Calibration.conditionalMoment (ν := volume.restrict (Icc 0 g.initial.Ly))
        (g.limitAssociatedDensity L.density) (fun w => (g.limitAssociatedVariance w)^β) g.q tx*
      Calibration.conditionalMoment (ν := volume.restrict (Icc 0 g.initial.Ly))
        (g.limitAssociatedDensity L.density) (fun w => ((g.limitAssociatedVariance w)⁻¹)^β) g.q tx))
      (activePriceMeasure g.T g.initial.Lx) ∧
    (∫ tx, g.q tx*(
      Calibration.conditionalMoment (ν := volume.restrict (Icc 0 g.initial.Ly))
        (g.limitAssociatedDensity L.density) (fun w => (g.limitAssociatedVariance w)^β) g.q tx*
      Calibration.conditionalMoment (ν := volume.restrict (Icc 0 g.initial.Ly))
        (g.limitAssociatedDensity L.density) (fun w => ((g.limitAssociatedVariance w)⁻¹)^β) g.q tx)
      ∂activePriceMeasure g.T g.initial.Lx) ≤
      (∫ w, (g.limitAssociatedVariance w)^(β*A)*g.limitAssociatedDensity L.density w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)^(1/A)*
      (∫ w, ((g.limitAssociatedVariance w)⁻¹)^(β*B)*g.limitAssociatedDensity L.density w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly)^(1/B) := by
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
  exact primitive_variance_holder_budget (g.limitAssociatedDensity L.density)
    g.limitAssociatedVariance g.q β A B hβ hAB hiP hp0 hpm hVm
    g.smooth_q.continuous.measurable (fun w => (g.coeff w.1.1).pV (w.1.2,w.2))
    g.active_q_positive (S.active_prescribed_marginal L.index L.strict_index L.density L.strong)
    hiPlus hiMinus
end SelectedFiniteDensitySequence
end
end LSV
