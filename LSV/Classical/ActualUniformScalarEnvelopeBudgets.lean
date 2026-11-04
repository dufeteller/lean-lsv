import LSV.ActualUniformScalarEnvelopeBudgets
import LSV.Classical.ActualTimewiseScalarEnvelopeBudgets

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The same uniform scalar-envelope product constant controls the four
conditional moments of the SAME constructed density. -/
theorem actual_uniform_scalar_envelope_budgets (hg : g.SmoothFactorTimeProfile)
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
      (volume.restrict (Icc 0 g.initial.Ly))) (δ C : ℝ)
    (hR : ∀ᵐ t ∂activeTimeMeasure g.T, δ ≤ t →
      (∫ y in Icc 0 g.initial.Ly, (U (t,y))^(β*A)*
        (∫ x in Icc 0 g.initial.Lx, L.density (t,(x,y))))^(1/A)*
      (∫ y in Icc 0 g.initial.Ly, (D (t,y))^(β*B)*
        (∫ x in Icc 0 g.initial.Lx, L.density (t,(x,y))))^(1/B) ≤ C) :
    let μ := volume.restrict (Icc 0 g.initial.Lx)
    let ν := volume.restrict (Icc 0 g.initial.Ly)
    ∀ᵐ t ∂activeTimeMeasure g.T, δ ≤ t →
      let P := fun z => L.density (t,z)
      let W := fun z => g.timeV (t,z)
      let Q := fun x => g.q (t,x)
      let M := Calibration.conditionalMoment (ν := ν) P W Q
      let K := fun x => M x*Calibration.conditionalMoment (ν := ν) P (fun z => (W z)⁻¹) Q x-1
      let R := (∫ y, (U (t,y))^(β*A)*(∫ x, P (x,y) ∂μ) ∂ν)^(1/A)*
        (∫ y, (D (t,y))^(β*B)*(∫ x, P (x,y) ∂μ) ∂ν)^(1/B)
      Integrable (fun z => (W z/M z.1)^β*P z) (μ.prod ν) ∧
      Integrable (fun z => ((W z/M z.1)⁻¹)^β*P z) (μ.prod ν) ∧
      (∫ z, (W z/M z.1)^β*P z ∂μ.prod ν) ≤ C ∧
      (∫ z, ((W z/M z.1)⁻¹)^β*P z ∂μ.prod ν) ≤ C ∧
      (∀ᵐ x ∂μ, 0 ≤ K x) ∧
      Integrable (fun x => Q x*(1+K x)^β) μ ∧
      Integrable (fun x => Q x*(K x)^β) μ ∧
      (∫ x, Q x*(1+K x)^β ∂μ) ≤ C ∧
      (∫ x, Q x*(K x)^β ∂μ) ≤ C := by
  have ht := S.actual_timewise_scalar_envelope_budgets hg L β A B hβ hAB U D
    hUm hDm hU0 hD0 hVU hVD hiU hiD
  filter_upwards [ht,hR] with t hx hb
  intro hδt
  have hb := hb hδt
  dsimp only at hx ⊢
  exact ⟨hx.1,hx.2.1,hx.2.2.1.trans hb,hx.2.2.2.1.trans hb,
    hx.2.2.2.2.1,hx.2.2.2.2.2.1,hx.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.1.trans hb,hx.2.2.2.2.2.2.2.2.trans hb⟩
end ClassicalSelectedFiniteDensitySequence
end
end LSV
