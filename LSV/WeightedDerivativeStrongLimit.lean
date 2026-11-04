import LSV.WeightedDistribution
import LSV.WeakEntropyLimit

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- The perspective inequality remains valid at a zero weight, provided
the derivative vanishes there. This condition is essential. -/
theorem derivative_perspective_pointwise (D c u : ℝ) (hc : 0 ≤ c)
    (hz : c=0 → D=0) : 2*D*u-c*u^2 ≤ D^2/c := by
  by_cases hcz : c=0
  · simp [hcz,hz hcz]
  have hcp : 0<c := lt_of_le_of_ne hc (Ne.symm hcz)
  apply (le_div_iff₀ hcp).mpr
  nlinarith [sq_nonneg (D-c*u)]

/-- Construction of a genuine weak derivative from strong convergence of
the density and the perspective weight. The derivatives of the limit are
not premises, nor is weak compactness of an Lr space invoked. Tests may be
space-time tests; eventual weak identities allow expanding spatial cells.
All convergence hypotheses below are obligations of the approximation,
not additional assumptions on the original LSV coefficients. -/
theorem weighted_derivative_of_strong_limit
    (pn cn Dn : ℕ → Ω → ℝ) (p c : Ω → ℝ)
    (test div : T →ₗ[ℝ] (Ω → ℝ))
    (hpn : ∀ n,Integrable (pn n) μ) (hcn : ∀ n,Integrable (cn n) μ)
    (hDn : ∀ n,Integrable (Dn n) μ)
    (hp : Integrable p μ) (hc : Integrable c μ)
    (hc0 : ∀ᵐ x ∂μ,0 ≤ c x)
    (hcn0 : ∀ n,∀ᵐ x ∂μ,0 ≤ cn n x)
    (hzero : ∀ n,∀ᵐ x ∂μ,cn n x=0 → Dn n x=0)
    (henergy : ∀ n,Integrable (fun x => (Dn n x)^2/cn n x) μ)
    (B : ℝ) (hB : ∀ᶠ n in atTop,(∫ x,(Dn n x)^2/cn n x ∂μ) ≤ B)
    (hm : ∀ φ,AEStronglyMeasurable (test φ) μ)
    (hdm : ∀ φ,AEStronglyMeasurable (div φ) μ)
    (hb : ∀ φ,∃ C,∀ᵐ x ∂μ,|test φ x| ≤ C)
    (hdb : ∀ φ,∃ C,∀ᵐ x ∂μ,|div φ x| ≤ C)
    (hweak : ∀ φ,∀ᶠ n in atTop,(∫ x,Dn n x*test φ x ∂μ)=
      -(∫ x,pn n x*div φ x ∂μ))
    (hplim : Tendsto (fun n => ∫ x,|pn n x-p x| ∂μ) atTop (𝓝 0))
    (hclim : Tendsto (fun n => ∫ x,|cn n x-c x| ∂μ) atTop (𝓝 0)) :
    ∃ D : Ω → ℝ,Integrable D μ ∧ Integrable (fun x => (D x)^2/c x) μ ∧
      (∀ φ,(∫ x,D x*test φ x ∂μ)=-(∫ x,p x*div φ x ∂μ)) ∧
      (∀ x,c x=0 → D x=0) ∧ (∫ x,(D x)^2/c x ∂μ) ≤ B := by
  have hprod (f : Ω → ℝ) (hf : Integrable f μ) (φ : T) :
      Integrable (fun x => f x*test φ x) μ := by
    obtain ⟨C,hC⟩ := hb φ
    exact hf.mul_bdd (hm φ) (hC.mono (fun _ hx => by simpa only [Real.norm_eq_abs] using hx))
  have hdivprod (f : Ω → ℝ) (hf : Integrable f μ) (φ : T) :
      Integrable (fun x => f x*div φ x) μ := by
    obtain ⟨C,hC⟩ := hdb φ
    exact hf.mul_bdd (hdm φ) (hC.mono (fun _ hx => by simpa only [Real.norm_eq_abs] using hx))
  have hsqprod (f : Ω → ℝ) (hf : Integrable f μ) (φ : T) :
      Integrable (fun x => f x*(test φ x)^2) μ := by
    obtain ⟨C,hC⟩ := hb φ
    apply hf.mul_bdd ((hm φ).pow 2) (c := C^2)
    filter_upwards [hC] with x hx
    simp only [Pi.pow_apply,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (test φ x))]
    nlinarith [sq_abs (test φ x),sq_abs C,abs_nonneg (test φ x),abs_nonneg C]
  have hlim (φ : T) : Tendsto
      (fun n => -2*(∫ x,pn n x*div φ x ∂μ)-(∫ x,cn n x*(test φ x)^2 ∂μ))
      atTop (𝓝 (-2*(∫ x,p x*div φ x ∂μ)-(∫ x,c x*(test φ x)^2 ∂μ))) := by
    obtain ⟨C,hC⟩ := hb φ
    obtain ⟨A,hA⟩ := hdb φ
    exact quadratic_dual_tendsto pn cn p c (test φ) (div φ) hpn hcn hp hc (hm φ) (hdm φ)
      |C| |A| (abs_nonneg _) (abs_nonneg _)
      (hC.mono (fun _ hx => hx.trans (le_abs_self _)))
      (hA.mono (fun _ hx => hx.trans (le_abs_self _))) hplim hclim
  have hbound (φ : T) :
      -2*(∫ x,p x*div φ x ∂μ)-(∫ x,c x*(test φ x)^2 ∂μ) ≤ B := by
    apply le_of_tendsto (hlim φ)
    filter_upwards [hweak φ,hB] with n hn hBn
    have hi := (hprod (Dn n) (hDn n) φ).const_mul 2
    have hci := hsqprod (cn n) (hcn n) φ
    have hle := integral_mono_ae (hi.sub hci) (henergy n) (by
      filter_upwards [hcn0 n,hzero n] with x hcx hzx
      simpa only [Pi.sub_apply,mul_assoc] using
        derivative_perspective_pointwise (Dn n x) (cn n x) (test φ x) hcx hzx)
    simp only [Pi.sub_apply] at hle
    rw [integral_sub hi hci,integral_const_mul,hn] at hle
    linarith
  have hmem (φ : T) : MemLp (test φ) 2
      (μ.withDensity (fun x => ENNReal.ofReal (c x))) := by
    apply (memLp_two_iff_integrable_sq
      ((hm φ).mono_ac (withDensity_absolutelyContinuous μ _))).mpr
    exact (integrable_weighted_measure c _ hc.aemeasurable hc0).mpr (hsqprod c hc φ)
  obtain ⟨D,hDi,hEi,hw,hz,he⟩ := distributional_fisher_identification
    p c test div hc.aemeasurable hc0 hc hmem (hdivprod p hp)
    ⟨B,by rintro _ ⟨φ,rfl⟩; exact hbound φ⟩
  refine ⟨D,hDi,hEi,hw,hz,?_⟩
  rw [he]
  exact csSup_le (range_nonempty _) (by rintro _ ⟨φ,rfl⟩; exact hbound φ)

end
end LSV
