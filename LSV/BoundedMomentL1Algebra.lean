import LSV.EntropyVitaliStrongDensity

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An L1 limit inherits a uniform bound; a.e. convergence is extracted
inside the proof and is not an additional convergence premise. -/
theorem bound_of_strong_L1 (fn : ℕ → Ω → ℝ) (f : Ω → ℝ) (C : ℝ)
    (hfn : ∀ n, Integrable (fn n) μ) (hf : Integrable f μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |fn n x| ≤ C)
    (ht : Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, |f x| ≤ C := by
  obtain ⟨k,_,hk⟩ := exists_subsequence_ae_of_L1 fn f hfn hf ht
  exact ae_bound_of_ae_tendsto (fun n => fn (k n)) f C (fun n => hb _) hk

/-- Strong L1 products from the two raw moment limits. No a.e. convergence
of either complete sequence is required. -/
theorem bounded_moment_product_L1 (fn gn : ℕ → Ω → ℝ) (f g : Ω → ℝ) (C : ℝ)
    (hfn : ∀ n, Integrable (fn n) μ) (hgn : ∀ n, Integrable (gn n) μ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hC : 0 ≤ C)
    (hb : ∀ n, ∀ᵐ x ∂μ, |fn n x| ≤ C)
    (htf : Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0))
    (htg : Tendsto (fun n => ∫ x, |gn n x-g x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => f x*g x) μ ∧
      Tendsto (fun n => ∫ x, |fn n x*gn n x-f x*g x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨k,hkmono,hk⟩ := exists_subsequence_ae_of_L1 fn f hfn hf htf
  have hfirst := bounded_multiplier_L1 (fun n => gn (k n)) (fun n => fn (k n)) g f C
    (fun n => hgn _) hg (fun n => (hfn _).aestronglyMeasurable) hf.aestronglyMeasurable
    hC (fun n => hb _) hk (htg.comp hkmono.tendsto_atTop)
  refine ⟨hfirst.1,?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨j,hj,hjae⟩ := exists_subsequence_ae_of_L1 (fun n => fn (ns n)) f
    (fun n => hfn _) hf (htf.comp hns)
  have hh := bounded_multiplier_L1 (fun n => gn (ns (j n))) (fun n => fn (ns (j n))) g f C
    (fun n => hgn _) hg (fun n => (hfn _).aestronglyMeasurable) hf.aestronglyMeasurable
    hC (fun n => hb _) hjae (htg.comp (hns.comp hj.tendsto_atTop))
  exact ⟨j,hh.2⟩

/-- Conditional quotient stability with a lower bound on the smooth fixed
approximation. The corresponding limit bound and all a.e. extractions are
proved internally; the conclusion concerns the entire original sequence. -/
theorem positive_moment_quotient_L1 (fn gn : ℕ → Ω → ℝ) (f g : Ω → ℝ) (lo : ℝ)
    (hfn : ∀ n, Integrable (fn n) μ) (hgn : ∀ n, Integrable (gn n) μ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hlo : 0 < lo)
    (hb : ∀ n, ∀ᵐ x ∂μ, lo ≤ fn n x)
    (htf : Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0))
    (htg : Tendsto (fun n => ∫ x, |gn n x-g x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => g x/f x) μ ∧
      Tendsto (fun n => ∫ x, |gn n x/fn n x-g x/f x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨k,hk,hkae⟩ := exists_subsequence_ae_of_L1 fn f hfn hf htf
  have hflo : ∀ᵐ x ∂μ, lo ≤ f x := by
    filter_upwards [ae_all_iff.mpr (fun n => hb (k n)),hkae] with x hx ht
    exact ge_of_tendsto ht (Eventually.of_forall hx)
  have him (n : ℕ) : AEStronglyMeasurable (fun x => (fn n x)⁻¹) μ :=
    (measurable_inv.comp_aemeasurable (hfn n).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hi : AEStronglyMeasurable (fun x => (f x)⁻¹) μ :=
    (measurable_inv.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hib (n : ℕ) : ∀ᵐ x ∂μ, |(fn n x)⁻¹| ≤ lo⁻¹ := by
    filter_upwards [hb n] with x hx
    rw [abs_of_pos (inv_pos.mpr (hlo.trans_le hx))]
    exact inv_anti₀ hlo hx
  have hlimb : ∀ᵐ x ∂μ, ‖(f x)⁻¹‖ ≤ lo⁻¹ := by
    filter_upwards [hflo] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hlo.trans_le hx))]
    exact inv_anti₀ hlo hx
  have hgi := hg.bdd_mul hi hlimb
  refine ⟨by simpa only [div_eq_mul_inv,mul_comm] using hgi,?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨j,hj,hjae⟩ := exists_subsequence_ae_of_L1 (fun n => fn (ns n)) f
    (fun n => hfn _) hf (htf.comp hns)
  have hae : ∀ᵐ x ∂μ, Tendsto (fun n => (fn (ns (j n)) x)⁻¹) atTop (𝓝 ((f x)⁻¹)) := by
    filter_upwards [hjae,hflo] with x hx hy
    exact hx.inv₀ (ne_of_gt (hlo.trans_le hy))
  have hh := bounded_multiplier_L1 (fun n => gn (ns (j n)))
    (fun n x => (fn (ns (j n)) x)⁻¹) g (fun x => (f x)⁻¹) lo⁻¹
    (fun n => hgn _) hg (fun n => him _) hi (inv_nonneg.mpr hlo.le)
    (fun n => hib _) hae (htg.comp (hns.comp hj.tendsto_atTop))
  refine ⟨j,?_⟩
  simpa only [div_eq_mul_inv,mul_comm] using hh.2
end
end LSV
