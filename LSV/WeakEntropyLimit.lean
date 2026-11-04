import LSV.TorusEntropy

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Continuity of testing under genuine L¹ convergence. No common pointwise
dominating function or uniform bound on the approximating densities is assumed. -/
theorem l1_test_integral_tendsto (f : ℕ → Ω → ℝ) (g φ : Ω → ℝ) (C : ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hφ : AEStronglyMeasurable φ μ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, |φ x| ≤ C)
    (hconv : Tendsto (fun n => ∫ x, |f n x-g x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x*φ x ∂μ) atTop (𝓝 (∫ x, g x*φ x ∂μ)) := by
  have hi (u : Ω → ℝ) (hu : Integrable u μ) : Integrable (fun x => u x*φ x) μ := by
    apply (hu.abs.const_mul C).mono' (hu.aestronglyMeasurable.mul hφ)
    filter_upwards [hb] with x hx
    simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,mul_comm C] using mul_le_mul_of_nonneg_left hx (abs_nonneg (u x))
  have hnorm (n : ℕ) : ‖(∫ x, f n x*φ x ∂μ)-(∫ x, g x*φ x ∂μ)‖ ≤
      C*(∫ x, |f n x-g x| ∂μ) := by
    rw [← integral_sub (hi _ (hf n)) (hi _ hg),← integral_const_mul]
    apply le_trans (norm_integral_le_integral_norm _)
    apply integral_mono_ae
      ((hi _ (hf n)).sub (hi _ hg)).norm (((hf n).sub hg).abs.const_mul C)
    filter_upwards [hb] with x hx
    have he : f n x*φ x-g x*φ x = (f n x-g x)*φ x := by ring
    simp only [Pi.sub_apply] at *
    rw [he,Real.norm_eq_abs,abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (le_of_eq (mul_comm _ _))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg _) hnorm (by simpa using hconv.const_mul C))

/-- Passage of the entropy inequality by the variational definition of the
weak dissipation. This proves the lower-semicontinuity step rather than assuming
convergence of the dissipation. Analytic convergence of entropy and sources
is explicitly required and is NOT established by this abstract lemma. -/
theorem variational_entropy_limit {Φ : Type*} [Nonempty Φ]
    (En Gn Dn err : ℕ → ℝ) (E G c : ℝ) (Qn : ℕ → Φ → ℝ) (Q : Φ → ℝ)
    (hc : 0 < c)
    (hE : Tendsto En atTop (𝓝 E)) (hG : Tendsto Gn atTop (𝓝 G))
    (herr : Tendsto err atTop (𝓝 0))
    (hQ : ∀ φ, Tendsto (fun n => Qn n φ) atTop (𝓝 (Q φ)))
    (hdual : ∀ n φ, Qn n φ ≤ Dn n)
    (hineq : ∀ n, En n+c*Dn n ≤ Gn n+err n) :
    E+c*sSup (Set.range Q) ≤ G := by
  have hfield (φ : Φ) : E+c*Q φ ≤ G := by
    have hl := hE.add ((hQ φ).const_mul c)
    have hr := hG.add herr
    have hh := le_of_tendsto_of_tendsto hl hr
      (Eventually.of_forall (fun n => le_trans
        (by have h := mul_le_mul_of_nonneg_left (hdual n φ) (le_of_lt hc); linarith)
        (hineq n)))
    simpa using hh
  have hbound : ∀ φ, Q φ ≤ (G-E)/c := by
    intro φ
    apply (le_div_iff₀ hc).mpr
    nlinarith [hfield φ]
  have hs : sSup (Set.range Q) ≤ (G-E)/c := by
    apply csSup_le (Set.range_nonempty Q)
    rintro _ ⟨φ,rfl⟩
    exact hbound φ
  have hh := mul_le_mul_of_nonneg_left hs (le_of_lt hc)
  have he : c*((G-E)/c) = G-E := by field_simp
  rw [he] at hh
  linarith


/-- The dual quadratic form is continuous in its two coefficients for L¹.
The test and its divergence are bounded, as for smooth tests on a compact torus. -/
theorem quadratic_dual_tendsto (pn cn : ℕ → Ω → ℝ) (p c ψ divψ : Ω → ℝ)
    (hp : ∀ n, Integrable (pn n) μ) (hc : ∀ n, Integrable (cn n) μ)
    (hpl : Integrable p μ) (hcl : Integrable c μ)
    (hψ : AEStronglyMeasurable ψ μ) (hdiv : AEStronglyMeasurable divψ μ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbψ : ∀ᵐ x ∂μ, |ψ x| ≤ C) (hbdiv : ∀ᵐ x ∂μ, |divψ x| ≤ B)
    (hpn : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0))
    (hcn : Tendsto (fun n => ∫ x, |cn n x-c x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => -2*(∫ x, pn n x*divψ x ∂μ)-∫ x, cn n x*(ψ x)^2 ∂μ)
      atTop (𝓝 (-2*(∫ x, p x*divψ x ∂μ)-∫ x, c x*(ψ x)^2 ∂μ)) := by
  have hpconv := l1_test_integral_tendsto pn p divψ B hp hpl hdiv hB hbdiv hpn
  have hs : ∀ᵐ x ∂μ, |(ψ x)^2| ≤ C^2 := by
    filter_upwards [hbψ] with x hx
    rw [abs_of_nonneg (sq_nonneg _)]
    have hh := abs_le.mp hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hh.1)]
  have hcconv := l1_test_integral_tendsto cn c (fun x => (ψ x)^2) (C^2)
    hc hcl (hψ.pow 2) (sq_nonneg C) hs hcn
  exact (hpconv.const_mul (-2)).sub hcconv

/-- A genuine lower-semicontinuity consequence: the supremum over dual tests
is bounded by any common limiting upper bound for the approximating energies.
No weak derivative of the limit, or LSC of that derivative, is assumed. -/
theorem variational_lower_semicontinuity {Φ : Type*} [Nonempty Φ]
    (Qn : ℕ → Φ → ℝ) (Q : Φ → ℝ) (Dn : ℕ → ℝ) (B : ℝ)
    (hQ : ∀ φ, Tendsto (fun n => Qn n φ) atTop (𝓝 (Q φ)))
    (hdual : ∀ n φ, Qn n φ ≤ Dn n)
    (hbound : ∀ᶠ n in atTop, Dn n ≤ B) : sSup (Set.range Q) ≤ B := by
  apply csSup_le (Set.range_nonempty Q)
  rintro _ ⟨φ,rfl⟩
  apply le_of_tendsto (hQ φ)
  exact hbound.mono (fun n hn => (hdual n φ).trans hn)

/-- Stability of a weak linear PDE pairing under strong L¹ convergence of all
fluxes. The equation is tested against a fixed smooth function; its derivatives
appear as bounded measurable weights. This does not construct the sequence. -/
theorem weak_flux_equation_limit {ι : Type*} [Fintype ι]
    (fn : ℕ → ι → Ω → ℝ) (f : ι → Ω → ℝ) (φ : ι → Ω → ℝ)
    (C : ι → ℝ) (R : ℝ)
    (hfn : ∀ n i, Integrable (fn n i) μ) (hf : ∀ i, Integrable (f i) μ)
    (hφ : ∀ i, AEStronglyMeasurable (φ i) μ) (hC : ∀ i, 0 ≤ C i)
    (hb : ∀ i, ∀ᵐ x ∂μ, |φ i x| ≤ C i)
    (hconv : ∀ i, Tendsto (fun n => ∫ x, |fn n i x-f i x| ∂μ) atTop (𝓝 0))
    (hweak : ∀ n, (∑ i, ∫ x, fn n i x*φ i x ∂μ) = R) :
    (∑ i, ∫ x, f i x*φ i x ∂μ) = R := by
  have ht : Tendsto (fun n => ∑ i, ∫ x, fn n i x*φ i x ∂μ) atTop
      (𝓝 (∑ i, ∫ x, f i x*φ i x ∂μ)) := by
    apply tendsto_finsetSum
    intro i _
    exact l1_test_integral_tendsto (fun n => fn n i) (f i) (φ i) (C i)
      (fun n => hfn n i) (hf i) (hφ i) (hC i) (hb i) (hconv i)
  have hcst : Tendsto (fun _ : ℕ => R) atTop (𝓝 R) := tendsto_const_nhds
  have he : (fun n => ∑ i, ∫ x, fn n i x*φ i x ∂μ) = (fun _ => R) := funext hweak
  rw [he] at ht
  exact tendsto_nhds_unique ht hcst


/-- Distributional entropy transfer for a fixed time test. Strong L¹ convergence
of E_n and G_n is turned into convergence of the tested terms internally.
The remaining convergence hypotheses are proof obligations of the construction,
not additional assumptions imposed on the book's original coefficients. -/
theorem entropy_test_limit {Φ : Type*} [Nonempty Φ]
    (En Gn : ℕ → Ω → ℝ) (E G ξ ξt : Ω → ℝ)
    (Dn err : ℕ → ℝ) (Qn : ℕ → Φ → ℝ) (Q : Φ → ℝ)
    (c B C : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hEn : ∀ n, Integrable (En n) μ) (hGn : ∀ n, Integrable (Gn n) μ)
    (hE : Integrable E μ) (hG : Integrable G μ)
    (hξ : AEStronglyMeasurable ξ μ) (hξt : AEStronglyMeasurable ξt μ)
    (hbξ : ∀ᵐ t ∂μ, |ξ t| ≤ B) (hbξt : ∀ᵐ t ∂μ, |ξt t| ≤ C)
    (hEc : Tendsto (fun n => ∫ t, |En n t-E t| ∂μ) atTop (𝓝 0))
    (hGc : Tendsto (fun n => ∫ t, |Gn n t-G t| ∂μ) atTop (𝓝 0))
    (herr : Tendsto err atTop (𝓝 0))
    (hQ : ∀ φ, Tendsto (fun n => Qn n φ) atTop (𝓝 (Q φ)))
    (hdual : ∀ n φ, Qn n φ ≤ Dn n)
    (hineq : ∀ n, -(∫ t, En n t*ξt t ∂μ)+c*Dn n ≤ (∫ t, Gn n t*ξ t ∂μ)+err n) :
    -(∫ t, E t*ξt t ∂μ)+c*sSup (Set.range Q) ≤ ∫ t, G t*ξ t ∂μ := by
  apply variational_entropy_limit
    (fun n => -(∫ t, En n t*ξt t ∂μ)) (fun n => ∫ t, Gn n t*ξ t ∂μ)
    Dn err _ _ c Qn Q hc
    ((l1_test_integral_tendsto En E ξt C hEn hE hξt hC hbξt hEc).neg)
    (l1_test_integral_tendsto Gn G ξ B hGn hG hξ hB hbξ hGc)
    herr hQ hdual hineq

/-- Same weak PDE limit with a vanishing residual, as in Fourier approximation. -/
theorem weak_flux_equation_limit_residual {ι : Type*} [Fintype ι]
    (fn : ℕ → ι → Ω → ℝ) (f : ι → Ω → ℝ) (φ : ι → Ω → ℝ)
    (C : ι → ℝ) (Rn : ℕ → ℝ) (R : ℝ)
    (hfn : ∀ n i, Integrable (fn n i) μ) (hf : ∀ i, Integrable (f i) μ)
    (hφ : ∀ i, AEStronglyMeasurable (φ i) μ) (hC : ∀ i, 0 ≤ C i)
    (hb : ∀ i, ∀ᵐ x ∂μ, |φ i x| ≤ C i)
    (hconv : ∀ i, Tendsto (fun n => ∫ x, |fn n i x-f i x| ∂μ) atTop (𝓝 0))
    (hR : Tendsto Rn atTop (𝓝 R))
    (hweak : ∀ n, (∑ i, ∫ x, fn n i x*φ i x ∂μ) = Rn n) :
    (∑ i, ∫ x, f i x*φ i x ∂μ) = R := by
  have ht : Tendsto (fun n => ∑ i, ∫ x, fn n i x*φ i x ∂μ) atTop
      (𝓝 (∑ i, ∫ x, f i x*φ i x ∂μ)) := by
    apply tendsto_finsetSum
    intro i _
    exact l1_test_integral_tendsto (fun n => fn n i) (f i) (φ i) (C i)
      (fun n => hfn n i) (hf i) (hφ i) (hC i) (hb i) (hconv i)
  have he : (fun n => ∑ i, ∫ x, fn n i x*φ i x ∂μ) = Rn := funext hweak
  rw [he] at ht
  exact tendsto_nhds_unique ht hR

end
end LSV
