import LSV.GlobalEntropyConvergence
import LSV.ConditionalEntropyConvergence

open MeasureTheory Set Filter
open scoped Topology
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {κ : Measure X} {ν : Measure Y} [SFinite κ] [SFinite ν]

/-- Identification of weak conditional entropy with joint minus marginal
entropy, by Fubini. No positive lower bound on p is required. -/
theorem weak_conditional_entropy_identity (p : X × Y → ℝ) (q : X → ℝ)
    (hq : ∀ᵐ z ∂κ.prod ν, 0 < q z.1)
    (hmarg : ∀ᵐ x ∂κ, (∫ y, p (x,y) ∂ν) = q x)
    (hjoint : Integrable (fun z => p z*Real.log (p z)) (κ.prod ν))
    (hlog : Integrable (fun z => p z*Real.log (q z.1)) (κ.prod ν)) :
    Integrable (fun z => p z*Real.log (p z/q z.1)) (κ.prod ν) ∧
    (∫ z, p z*Real.log (p z/q z.1) ∂κ.prod ν) =
      (∫ z, p z*Real.log (p z) ∂κ.prod ν)-(∫ x, q x*Real.log (q x) ∂κ) := by
  have he : (fun z => p z*Real.log (p z/q z.1)) =ᵐ[κ.prod ν]
      (fun z => p z*Real.log (p z)-p z*Real.log (q z.1)) :=
    hq.mono (fun z hz => conditional_entropy_integrand _ _ hz)
  have hi : Integrable (fun z => p z*Real.log (p z/q z.1)) (κ.prod ν) :=
    (hjoint.sub hlog).congr he.symm
  refine ⟨hi,?_⟩
  rw [integral_congr_ae he,integral_sub hjoint hlog,integral_prod _ hlog]
  congr 1
  apply integral_congr_ae
  filter_upwards [hmarg] with x hx
  rw [integral_mul_const,hx]

/-- Gaussian scalar estimates give at most quadratic growth of |log q|.
This suffices for the preceding integrability premise using only the price
second moment already available in the book. -/
theorem integrable_log_marginal_of_growth {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (p q x : Z → ℝ) (C : ℝ)
    (hp : Integrable p μ) (hx : Integrable (fun z => (x z)^2*p z) μ)
    (hpp : ∀ᵐ z ∂μ, 0 ≤ p z) (hq : AEStronglyMeasurable (fun z => Real.log (q z)) μ)
    (hbound : ∀ᵐ z ∂μ, |Real.log (q z)| ≤ C*(1+(x z)^2)) :
    Integrable (fun z => p z*Real.log (q z)) μ := by
  apply ((hp.add hx).const_mul C).mono' (hp.aestronglyMeasurable.mul hq)
  filter_upwards [hpp,hbound] with z hz hb
  simp only [Pi.add_apply,Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg hz]
  have hh := mul_le_mul_of_nonneg_left hb hz
  nlinarith

/-- The actual time entropies E_n are the difference of the spatial integrals
of the joint and scalar entropy integrands. Both global L¹ limits imply
E_n→E in L¹(time), by contraction and subtraction. -/
theorem joint_marginal_entropy_time_L1
    {P : Type*} [MeasurableSpace P] {ρ : Measure P} [SFinite ρ]
    (Fn : ℕ → X × Y → ℝ) (F : X × Y → ℝ)
    (Gn : ℕ → X × P → ℝ) (G : X × P → ℝ)
    (hFn : ∀ n, Integrable (Fn n) (κ.prod ν)) (hF : Integrable F (κ.prod ν))
    (hGn : ∀ n, Integrable (Gn n) (κ.prod ρ)) (hG : Integrable G (κ.prod ρ))
    (hFt : Tendsto (fun n => ∫ z, |Fn n z-F z| ∂κ.prod ν) atTop (𝓝 0))
    (hGt : Tendsto (fun n => ∫ z, |Gn n z-G z| ∂κ.prod ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, |((∫ y, Fn n (t,y) ∂ν)-(∫ x, Gn n (t,x) ∂ρ))-
      ((∫ y, F (t,y) ∂ν)-(∫ x, G (t,x) ∂ρ))| ∂κ) atTop (𝓝 0) :=
  subtraction_L1_tendsto _ _ _ _
    (fun n => (hFn n).integral_prod_left) (fun n => (hGn n).integral_prod_left)
    hF.integral_prod_left hG.integral_prod_left
    (marginal_L1_tendsto Fn F hFn hF hFt) (marginal_L1_tendsto Gn G hGn hG hGt)

end
end LSV
