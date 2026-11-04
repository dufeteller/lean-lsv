import LSV.ActualTimewiseConditionalBudgets
import LSV.Classical.ActualConditionalPowerMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The same constructed density satisfies all conditional power budgets
at almost every time, with the original SPATIAL primitive bound R(t). -/
theorem actual_timewise_conditional_budgets (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B) :
    let μ := volume.restrict (Icc 0 g.initial.Lx)
    let ν := volume.restrict (Icc 0 g.initial.Ly)
    ∀ᵐ t ∂activeTimeMeasure g.T,
      let P := fun z => L.density (t,z)
      let W := fun z => g.timeV (t,z)
      let Q := fun x => g.q (t,x)
      let M := Calibration.conditionalMoment (ν := ν) P W Q
      let K := fun x => M x*Calibration.conditionalMoment (ν := ν) P (fun z => (W z)⁻¹) Q x-1
      let R := (∫ z, (W z)^(β*A)*P z ∂μ.prod ν)^(1/A)*
        (∫ z, ((W z)⁻¹)^(β*B)*P z ∂μ.prod ν)^(1/B)
      Integrable (fun z => (W z/M z.1)^β*P z) (μ.prod ν) ∧
      Integrable (fun z => ((W z/M z.1)⁻¹)^β*P z) (μ.prod ν) ∧
      (∫ z, (W z/M z.1)^β*P z ∂μ.prod ν) ≤ R ∧
      (∫ z, ((W z/M z.1)⁻¹)^β*P z ∂μ.prod ν) ≤ R ∧
      (∀ᵐ x ∂μ, 0 ≤ K x) ∧
      Integrable (fun x => Q x*(1+K x)^β) μ ∧
      Integrable (fun x => Q x*(K x)^β) μ ∧
      (∫ x, Q x*(1+K x)^β ∂μ) ≤ R ∧
      (∫ x, Q x*(K x)^β ∂μ) ≤ R := by
  have hle : (activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly) ≤
      (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    Measure.prod_mono Measure.restrict_le_self (le_refl _)
  have hiP := (L1.integrable_coeFn L.density).mono_measure hle
  have hp0 := L.nonnegative.filter_mono (ae_mono hle)
  have hiPlus := (S.continuous_weight_actual_density_integrable L
    (fun w => (g.timeV w)^(β*A))
    (hg.V.continuous.rpow_const (fun _ => Or.inr (mul_nonneg (by linarith) hAB.pos.le)))).mono_measure hle
  have hiMinus := (S.continuous_weight_actual_density_integrable L
    (fun w => ((g.timeV w)⁻¹)^(β*B))
    ((hg.V.continuous.inv₀ (fun w => ((g.coeff w.1).pV w.2).ne')).rpow_const
      (fun _ => Or.inr (mul_nonneg (by linarith) hAB.symm.pos.le)))).mono_measure hle
  exact timewise_conditional_budgets L.density g.timeV g.q β A B hβ hAB hiP hp0
    (Lp.stronglyMeasurable L.density).measurable hg.V.continuous.measurable
    g.continuous_q.measurable (fun w => (g.coeff w.1).pV w.2)
    g.active_q_positive (S.active_prescribed_marginal L.index L.strict_index L.density L.strong)
    hiPlus hiMinus
end ClassicalSelectedFiniteDensitySequence
end
end LSV
