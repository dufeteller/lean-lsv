import LSV.WeightedDerivativeStrongLimit

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- The derivative and its integrable shift enter a single test functional.
The shift is a density-weighted field, so its own unweighted integrability
or boundedness is never required. -/
def densityShiftedTestMap (p b : Ω → ℝ) (test div : T →ₗ[ℝ] (Ω → ℝ)) :
    T →ₗ[ℝ] (Ω → ℝ) where
  toFun φ x := p x*div φ x+b x*test φ x
  map_add' φ ψ := by ext x; simp only [map_add,Pi.add_apply]; ring
  map_smul' a φ := by
    ext x
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

/-- Strong convergence of p, the density-weighted shift and the perspective
weight constructs the actual weak derivative of the same limit p. This
does not assume the convergence of derivatives or any derivative of the
shift. It applies to the price score after its scalar multiplier has been
identified, as well as to any centered weak dissipation. -/
theorem shifted_weighted_derivative_of_strong_limit
    (pn bn cn Dn : ℕ → Ω → ℝ) (p b c : Ω → ℝ)
    (test div : T →ₗ[ℝ] (Ω → ℝ))
    (hpn : ∀ n,Integrable (pn n) μ) (hbn : ∀ n,Integrable (bn n) μ)
    (hcn : ∀ n,Integrable (cn n) μ) (hDn : ∀ n,Integrable (Dn n) μ)
    (hp : Integrable p μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hc0 : ∀ᵐ x ∂μ,0 ≤ c x)
    (hcn0 : ∀ n,∀ᵐ x ∂μ,0 ≤ cn n x)
    (hzero : ∀ n,∀ᵐ x ∂μ,cn n x=0 → Dn n x-bn n x=0)
    (henergy : ∀ n,Integrable (fun x => (Dn n x-bn n x)^2/cn n x) μ)
    (B : ℝ) (hB : ∀ᶠ n in atTop,(∫ x,(Dn n x-bn n x)^2/cn n x ∂μ) ≤ B)
    (hm : ∀ φ,AEStronglyMeasurable (test φ) μ)
    (hdm : ∀ φ,AEStronglyMeasurable (div φ) μ)
    (hbt : ∀ φ,∃ C,∀ᵐ x ∂μ,|test φ x| ≤ C)
    (hbd : ∀ φ,∃ C,∀ᵐ x ∂μ,|div φ x| ≤ C)
    (hweak : ∀ φ,∀ᶠ n in atTop,(∫ x,Dn n x*test φ x ∂μ)=
      -(∫ x,pn n x*div φ x ∂μ))
    (hplim : Tendsto (fun n => ∫ x,|pn n x-p x| ∂μ) atTop (𝓝 0))
    (hblim : Tendsto (fun n => ∫ x,|bn n x-b x| ∂μ) atTop (𝓝 0))
    (hclim : Tendsto (fun n => ∫ x,|cn n x-c x| ∂μ) atTop (𝓝 0)) :
    ∃ D : Ω → ℝ,Integrable D μ ∧ Integrable (fun x => (D x-b x)^2/c x) μ ∧
      (∀ φ,(∫ x,D x*test φ x ∂μ)=-(∫ x,p x*div φ x ∂μ)) ∧
      (∀ x,c x=0 → D x-b x=0) ∧ (∫ x,(D x-b x)^2/c x ∂μ) ≤ B := by
  have hprod (f : Ω → ℝ) (hf : Integrable f μ) (φ : T) :
      Integrable (fun x => f x*test φ x) μ := by
    obtain ⟨C,hC⟩ := hbt φ
    exact hf.mul_bdd (hm φ) (by simpa only [Real.norm_eq_abs] using hC)
  have hdprod (f : Ω → ℝ) (hf : Integrable f μ) (φ : T) :
      Integrable (fun x => f x*div φ x) μ := by
    obtain ⟨C,hC⟩ := hbd φ
    exact hf.mul_bdd (hdm φ) (by simpa only [Real.norm_eq_abs] using hC)
  have hsqprod (f : Ω → ℝ) (hf : Integrable f μ) (φ : T) :
      Integrable (fun x => f x*(test φ x)^2) μ := by
    obtain ⟨C,hC⟩ := hbt φ
    apply hf.mul_bdd ((hm φ).pow 2) (c := C^2)
    filter_upwards [hC] with x hx
    simp only [Pi.pow_apply,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (test φ x))]
    nlinarith [sq_abs (test φ x),sq_abs C,abs_nonneg (test φ x),abs_nonneg C]
  let Q := fun φ : T => -2*(∫ x,p x*div φ x ∂μ)-
    2*(∫ x,b x*test φ x ∂μ)-(∫ x,c x*(test φ x)^2 ∂μ)
  have hbound (φ : T) : Q φ ≤ B := by
    obtain ⟨C,hC⟩ := hbt φ
    obtain ⟨A,hA⟩ := hbd φ
    have hpconv := l1_test_integral_tendsto pn p (div φ) |A| hpn hp (hdm φ)
      (abs_nonneg _) (hA.mono (fun _ hx => hx.trans (le_abs_self _))) hplim
    have hbconv := l1_test_integral_tendsto bn b (test φ) |C| hbn hb (hm φ)
      (abs_nonneg _) (hC.mono (fun _ hx => hx.trans (le_abs_self _))) hblim
    have hcconv := l1_test_integral_tendsto cn c (fun x => (test φ x)^2) (C^2)
      hcn hc ((hm φ).pow 2) (sq_nonneg _) (by
        filter_upwards [hC] with x hx
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_abs (test φ x),sq_abs C,abs_nonneg (test φ x),abs_nonneg C]) hclim
    apply le_of_tendsto (((hpconv.const_mul (-2)).sub (hbconv.const_mul 2)).sub hcconv)
    filter_upwards [hweak φ,hB] with n hn hBn
    have hi : Integrable (fun x => 2*((Dn n x-bn n x)*test φ x)) μ :=
      (hprod (Dn n-bn n) ((hDn n).sub (hbn n)) φ).const_mul 2
    have hcφ := hsqprod (cn n) (hcn n) φ
    have hle := integral_mono_ae (hi.sub hcφ) (henergy n) (by
      filter_upwards [hcn0 n,hzero n] with x hcx hzx
      simpa only [Pi.sub_apply,mul_assoc] using
        derivative_perspective_pointwise (Dn n x-bn n x) (cn n x) (test φ x) hcx hzx)
    have hsplit : (∫ x,(Dn n x-bn n x)*test φ x ∂μ)=
        (∫ x,Dn n x*test φ x ∂μ)-(∫ x,bn n x*test φ x ∂μ) := by
      simp only [sub_mul]
      exact integral_sub (hprod (Dn n) (hDn n) φ) (hprod (bn n) (hbn n) φ)
    simp only [Pi.sub_apply] at hle
    rw [integral_sub hi hcφ,integral_const_mul,hsplit,hn] at hle
    linarith
  have hmem (φ : T) : MemLp (test φ) 2
      (μ.withDensity (fun x => ENNReal.ofReal (c x))) := by
    apply (memLp_two_iff_integrable_sq
      ((hm φ).mono_ac (withDensity_absolutelyContinuous μ _))).mpr
    exact (integrable_weighted_measure c _ hc.aemeasurable hc0).mpr (hsqprod c hc φ)
  have hfi (φ : T) : Integrable
      (fun x => (1:ℝ)*densityShiftedTestMap p b test div φ x) μ := by
    change Integrable (fun x => 1*(p x*div φ x+b x*test φ x)) μ
    simp only [one_mul]
    exact (hdprod p hp φ).add (hprod b hb φ)
  have hEq (φ : T) :
      -2*(∫ x,(1:ℝ)*densityShiftedTestMap p b test div φ x ∂μ)-
        (∫ x,c x*(test φ x)^2 ∂μ)=Q φ := by
    simp only [densityShiftedTestMap,LinearMap.coe_mk,AddHom.coe_mk,one_mul]
    rw [integral_add (hdprod p hp φ) (hprod b hb φ)]
    dsimp [Q]
    ring
  obtain ⟨G,hGi,hEi,hw,hz,he⟩ := distributional_fisher_identification
    (fun _ => 1) c test (densityShiftedTestMap p b test div) hc.aemeasurable hc0 hc hmem hfi
    ⟨B,by rintro _ ⟨φ,rfl⟩; exact (hEq φ).trans_le (hbound φ)⟩
  have henergyEq : (fun x => (G x+b x-b x)^2/c x)=(fun x => (G x)^2/c x) := by
    ext x; ring
  refine ⟨fun x => G x+b x,hGi.add hb,henergyEq.symm ▸ hEi,?_,?_,?_⟩
  · intro φ
    have hh := hw φ
    simp only [densityShiftedTestMap,LinearMap.coe_mk,AddHom.coe_mk,one_mul] at hh
    rw [integral_add (hdprod p hp φ) (hprod b hb φ)] at hh
    simp only [add_mul]
    rw [integral_add (hprod G hGi φ) (hprod b hb φ),hh]
    ring
  · intro x hx
    simpa only [add_sub_cancel_right] using hz x hx
  · rw [henergyEq,he]
    exact csSup_le (range_nonempty _) (by rintro _ ⟨φ,rfl⟩; exact (hEq φ).trans_le (hbound φ))

end
end LSV
