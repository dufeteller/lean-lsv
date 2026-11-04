import LSV.ActualTimewiseScalarEnvelopeBudgets
import LSV.Classical.ActualTimewiseConditionalBudgets

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Scalar envelopes of the SAME actual density give all four timewise
budgets. No joint primitive moment is supplied or bounded by torus minima. -/
theorem actual_timewise_scalar_envelope_budgets (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B)
    (U D : ℝ × ℝ → ℝ) (hUm : Measurable U) (hDm : Measurable D)
    (hU0 : ∀ w, 0 ≤ U w) (hD0 : ∀ w, 0 ≤ D w)
    (hVU : ∀ᵐ t ∂activeTimeMeasure g.T, ∀ z, g.timeV (t,z) ≤ U (t,z.2))
    (hVD : ∀ᵐ t ∂activeTimeMeasure g.T, ∀ z, (g.timeV (t,z))⁻¹ ≤ D (t,z.2))
    (hiU : ∀ᵐ t ∂activeTimeMeasure g.T, Integrable
      (fun y => (U (t,y))^(β*A)*(∫ x in Icc 0 g.initial.Lx, L.density (t,(x,y))))
      (volume.restrict (Icc 0 g.initial.Ly)))
    (hiD : ∀ᵐ t ∂activeTimeMeasure g.T, Integrable
      (fun y => (D (t,y))^(β*B)*(∫ x in Icc 0 g.initial.Lx, L.density (t,(x,y))))
      (volume.restrict (Icc 0 g.initial.Ly))) :
    let μ := volume.restrict (Icc 0 g.initial.Lx)
    let ν := volume.restrict (Icc 0 g.initial.Ly)
    ∀ᵐ t ∂activeTimeMeasure g.T,
      let P := fun z => L.density (t,z)
      let W := fun z => g.timeV (t,z)
      let Q := fun x => g.q (t,x)
      let M := Calibration.conditionalMoment (ν := ν) P W Q
      let K := fun x => M x*Calibration.conditionalMoment (ν := ν) P (fun z => (W z)⁻¹) Q x-1
      let R := (∫ y, (U (t,y))^(β*A)*(∫ x, P (x,y) ∂μ) ∂ν)^(1/A)*
        (∫ y, (D (t,y))^(β*B)*(∫ x, P (x,y) ∂μ) ∂ν)^(1/B)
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
  exact timewise_scalar_envelope_budgets L.density g.timeV g.q U D β A B hβ hAB
    ((L1.integrable_coeFn L.density).mono_measure hle)
    (L.nonnegative.filter_mono (ae_mono hle))
    (Lp.stronglyMeasurable L.density).measurable hg.V.continuous.measurable
    g.continuous_q.measurable (fun w => (g.coeff w.1).pV w.2)
    g.active_q_positive (S.active_prescribed_marginal L.index L.strict_index L.density L.strong)
    hUm hDm hU0 hD0 hVU hVD hiU hiD
end ClassicalSelectedFiniteDensitySequence
end
end LSV
