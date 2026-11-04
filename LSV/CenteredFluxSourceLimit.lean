import LSV.BoundedMomentL1Algebra

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Quadratic centered source continuity from strong L1 of the flux and the
centering field. Whole-sequence a.e. convergence of n is NOT a premise. -/
theorem centered_flux_source_L1
    (Fn an Ln nn : ℕ → Ω → ℝ) (F a L n : Ω → ℝ) (A B C : ℝ)
    (hFn : ∀ j, Integrable (Fn j) μ) (hF : Integrable F μ)
    (hnn : ∀ j, Integrable (nn j) μ) (hn : Integrable n μ)
    (han : ∀ j, AEStronglyMeasurable (an j) μ)
    (hLn : ∀ j, AEStronglyMeasurable (Ln j) μ)
    (ha : AEStronglyMeasurable a μ) (hL : AEStronglyMeasurable L μ)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hb : ∀ j, ∀ᵐ w ∂μ, |an j w|≤A ∧ |Ln j w|≤B ∧ |nn j w|≤C)
    (hat : ∀ᵐ w ∂μ, Tendsto (fun j => an j w) atTop (𝓝 (a w)))
    (hLt : ∀ᵐ w ∂μ, Tendsto (fun j => Ln j w) atTop (𝓝 (L w)))
    (hFt : Tendsto (fun j => ∫ w, |Fn j w-F w| ∂μ) atTop (𝓝 0))
    (hnt : Tendsto (fun j => ∫ w, |nn j w-n w| ∂μ) atTop (𝓝 0)) :
    Integrable (fun w => a w*(L w-n w)^2*F w) μ ∧
      Tendsto (fun j => ∫ w,
        |an j w*(Ln j w-nn j w)^2*Fn j w-a w*(L w-n w)^2*F w| ∂μ)
        atTop (𝓝 0) := by
  have bound (j : ℕ) : ∀ᵐ w ∂μ, |an j w*(Ln j w-nn j w)^2|≤A*(B+C)^2 := by
    filter_upwards [hb j] with w hw
    have hd : |Ln j w-nn j w|≤B+C := (abs_sub _ _).trans (add_le_add hw.2.1 hw.2.2)
    have hs : (Ln j w-nn j w)^2≤(B+C)^2 := by
      have hh := mul_le_mul hd hd (abs_nonneg _) (add_nonneg hB hC)
      simpa only [← sq, sq_abs] using hh
    rw [abs_mul,abs_of_nonneg (sq_nonneg (Ln j w-nn j w))]
    exact mul_le_mul hw.1 hs (sq_nonneg _) hA
  have apply_subsequence (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
      (hkae : ∀ᵐ w ∂μ, Tendsto (fun j => nn (k j) w) atTop (𝓝 (n w))) :
      Integrable (fun w => a w*(L w-n w)^2*F w) μ ∧
      Tendsto (fun j => ∫ w,
        |an (k j) w*(Ln (k j) w-nn (k j) w)^2*Fn (k j) w-a w*(L w-n w)^2*F w| ∂μ)
        atTop (𝓝 0) := by
    apply bounded_multiplier_L1 (fun j => Fn (k j))
      (fun j w => an (k j) w*(Ln (k j) w-nn (k j) w)^2) F
      (fun w => a w*(L w-n w)^2) (A*(B+C)^2)
      (fun j => hFn _) hF
      (fun j => (han _).mul (((hLn _).sub (hnn _).aestronglyMeasurable).pow 2))
      (ha.mul ((hL.sub hn.aestronglyMeasurable).pow 2)) (mul_nonneg hA (sq_nonneg _))
      (fun j => bound _)
    · filter_upwards [hat,hLt,hkae] with w hw hv hz
      exact (hw.comp hk).mul (((hv.comp hk).sub hz).pow 2)
    · exact hFt.comp hk
  obtain ⟨k,hk,hkae⟩ := exists_subsequence_ae_of_L1 nn n hnn hn hnt
  refine ⟨(apply_subsequence k hk.tendsto_atTop hkae).1,?_⟩
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨j,hj,hjae⟩ := exists_subsequence_ae_of_L1 (fun i => nn (f i)) n
    (fun i => hnn _) hn (hnt.comp hf)
  exact ⟨j,(apply_subsequence (f ∘ j) (hf.comp hj.tendsto_atTop) hjae).2⟩

/-- Lifting a scalar field to a finite factor interval preserves integrability. -/
theorem price_field_lift_integrable (ν : Measure ℝ) (μ : Measure (ℝ × ℝ))
    [SFinite μ] [IsFiniteMeasure ν] (f : ℝ × ℝ → ℝ) (hf : Integrable f μ) :
    Integrable (fun w : (ℝ × ℝ) × ℝ => f w.1) (μ.prod ν) := by
  simpa using hf.mul_prod (integrable_const (1:ℝ) : Integrable (fun _ : ℝ => (1:ℝ)) ν)

theorem price_field_lift_L1 (μ : Measure (ℝ × ℝ)) (ν : Measure ℝ)
    [SFinite μ] [IsFiniteMeasure ν] (fn : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (hfn : ∀ j, Integrable (fn j) μ) (hf : Integrable f μ)
    (ht : Tendsto (fun j => ∫ tx, |fn j tx-f tx| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ w : (ℝ × ℝ) × ℝ, |fn j w.1-f w.1| ∂μ.prod ν) atTop (𝓝 0) := by
  have he (j : ℕ) : (∫ w : (ℝ × ℝ) × ℝ, |fn j w.1-f w.1| ∂μ.prod ν)=
      (∫ tx, |fn j tx-f tx| ∂μ)*(∫ _ : ℝ, (1:ℝ) ∂ν) := by
    simpa using integral_prod_mul (fun tx => |fn j tx-f tx|) (fun _ : ℝ => (1:ℝ))
  simpa only [he,zero_mul] using ht.mul_const (∫ _ : ℝ, (1:ℝ) ∂ν)
end
end LSV
