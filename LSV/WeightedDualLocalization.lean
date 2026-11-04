import LSV.ActualTotalDissipationIdentification

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A bounded nonnegative weight preserves exact variational energies.
Approximating the unweighted supremum controls the weighted square-completion
error. No smooth square root, density of tests, or new weak derivative is
assumed. -/
theorem weighted_dual_localization {Ω A : Type*} [MeasurableSpace Ω] [Nonempty A]
    (μ : Measure Ω) (e : Ω → ℝ) (d : A → Ω → ℝ) (f : Ω → ℝ) (C : ℝ)
    (he : Integrable e μ) (hd : ∀ a, Integrable (d a) μ)
    (hf : AEStronglyMeasurable f μ) (hC : 0≤C)
    (hfb : ∀ᵐ x ∂μ, 0≤f x ∧ f x≤C)
    (hgap : ∀ a, ∀ᵐ x ∂μ, d a x≤e x)
    (hexact : (∫ x, e x ∂μ)=sSup (range (fun a => ∫ x, d a x ∂μ))) :
    Integrable (fun x => f x*e x) μ ∧
      (∫ x, f x*e x ∂μ)=sSup (range (fun a => ∫ x, f x*d a x ∂μ)) := by
  have hb : ∀ᵐ x ∂μ, ‖f x‖≤C := hfb.mono (fun x hx => by rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2)
  have hfe := he.bdd_mul hf hb
  have hfd (a : A) := (hd a).bdd_mul hf hb
  let E := ∫ x, e x ∂μ
  let Q := fun a => ∫ x, d a x ∂μ
  let F := ∫ x, f x*e x ∂μ
  let P := fun a => ∫ x, f x*d a x ∂μ
  have hQ : BddAbove (range Q) := by
    refine ⟨E,?_⟩
    rintro _ ⟨a,rfl⟩
    exact integral_mono_ae (hd a) he (hgap a)
  have hP : BddAbove (range P) := by
    refine ⟨F,?_⟩
    rintro _ ⟨a,rfl⟩
    exact integral_mono_ae (hfd a) hfe ((hfb.and (hgap a)).mono (fun x hx => mul_le_mul_of_nonneg_left hx.2 hx.1.1))
  have herr (a : A) : F-P a≤C*(E-Q a) := by
    have h1 : Integrable (fun x => f x*(e x-d a x)) μ := (he.sub (hd a)).bdd_mul hf hb
    have h2 : Integrable (fun x => C*(e x-d a x)) μ := (he.sub (hd a)).const_mul C
    have hh := integral_mono_ae h1 h2 ((hfb.and (hgap a)).mono (fun x hx =>
      mul_le_mul_of_nonneg_right hx.1.2 (sub_nonneg.mpr hx.2)))
    have hs1 : (∫ x, f x*(e x-d a x) ∂μ)=F-P a := by
      dsimp [F,P]
      simp_rw [mul_sub]
      rw [integral_sub hfe (hfd a)]
    have hs2 : (∫ x, C*(e x-d a x) ∂μ)=C*(E-Q a) := by
      rw [integral_const_mul,integral_sub he (hd a)]
    rwa [hs1,hs2] at hh
  refine ⟨hfe,le_antisymm ?_ ?_⟩
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hδ : 0<ε/(C+1) := div_pos hε (by linarith)
    have hE : E=sSup (range Q) := hexact
    obtain ⟨q,⟨a,rfl⟩,ha⟩ := exists_lt_of_lt_csSup (range_nonempty Q)
      (show E-ε/(C+1)<sSup (range Q) by rw [← hE]; linarith)
    have hqa : E-Q a<ε/(C+1) := by linarith
    have heqa : 0≤E-Q a := sub_nonneg.mpr (le_csSup hQ (mem_range_self a) |>.trans_eq hE.symm)
    have hcδ : C*(E-Q a)<ε := by
      have hle := mul_le_mul_of_nonneg_right (show C≤C+1 by linarith) heqa
      have hlt := (mul_lt_mul_of_pos_left hqa (show 0<C+1 by linarith))
      rw [mul_div_cancel₀ ε (ne_of_gt (show 0<C+1 by linarith))] at hlt
      exact hle.trans_lt hlt
    have hpa := le_csSup hP (mem_range_self a)
    have hh := herr a
    change F≤sSup (range P)+ε
    linarith
  · apply csSup_le (range_nonempty P)
    rintro _ ⟨a,rfl⟩
    exact integral_mono_ae (hfd a) hfe ((hfb.and (hgap a)).mono (fun x hx => mul_le_mul_of_nonneg_left hx.2 hx.1.1))
end
end LSV
