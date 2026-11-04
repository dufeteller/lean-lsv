import LSV.ConditionalProductHolderBudget

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The exact primitive beta*A / beta*B budget of M3 controls the product
of conditional beta moments. No separate lower primitive moment is added. -/
theorem primitive_variance_holder_budget (p V : X × Y → ℝ) (q : X → ℝ)
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hpm : Measurable p) (hVm : Measurable V) (hqm : Measurable q)
    (hV0 : ∀ w, 0 < V w) (hq0 : ∀ᵐ x ∂μ, 0 < q x)
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q)
    (hiPlus : Integrable (fun w => (V w)^(β*A)*p w) (μ.prod ν))
    (hiMinus : Integrable (fun w => ((V w)⁻¹)^(β*B)*p w) (μ.prod ν)) :
    Integrable (fun x => q x*(
      Calibration.conditionalMoment (ν := ν) p (fun w => (V w)^β) q x*
      Calibration.conditionalMoment (ν := ν) p (fun w => ((V w)⁻¹)^β) q x)) μ ∧
    (∫ x, q x*(Calibration.conditionalMoment (ν := ν) p (fun w => (V w)^β) q x*
      Calibration.conditionalMoment (ν := ν) p (fun w => ((V w)⁻¹)^β) q x) ∂μ) ≤
      (∫ w, (V w)^(β*A)*p w ∂μ.prod ν)^(1/A)*
      (∫ w, ((V w)⁻¹)^(β*B)*p w ∂μ.prod ν)^(1/B) := by
  have hePlus : (fun w => ((V w)^β)^A*p w)=(fun w => (V w)^(β*A)*p w) := by
    funext w
    rw [← Real.rpow_mul (hV0 w).le]
  have heMinus : (fun w => (((V w)⁻¹)^β)^B*p w)=(fun w => ((V w)⁻¹)^(β*B)*p w) := by
    funext w
    rw [← Real.rpow_mul (inv_nonneg.mpr (hV0 w).le)]
  have hiFA : Integrable (fun w => ((V w)^β)^A*p w) (μ.prod ν) := hePlus ▸ hiPlus
  have hiGB : Integrable (fun w => (((V w)⁻¹)^β)^B*p w) (μ.prod ν) := heMinus ▸ hiMinus
  have hh := conditional_product_holder_budget p (fun w => (V w)^β) (fun w => ((V w)⁻¹)^β) q A B hAB
    hp hp0 hpm (hVm.pow_const β) (hVm.inv.pow_const β) hqm
    (fun w => Real.rpow_nonneg (hV0 w).le β)
    (fun w => Real.rpow_nonneg (inv_nonneg.mpr (hV0 w).le) β) hq0 hm hiFA hiGB
  rw [hePlus,heMinus] at hh
  exact hh
end
end LSV
