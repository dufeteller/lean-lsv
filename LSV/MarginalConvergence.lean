import LSV.WeakEntropyLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Taking a spatial marginal is an L¹ contraction. This converts the
space-time entropy/source convergence to the book's L¹ convergence in time. -/
theorem marginal_L1_contraction (f g : X × Y → ℝ)
    (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν)) :
    (∫ x, |(∫ y, f (x,y) ∂ν)-(∫ y, g (x,y) ∂ν)| ∂μ) ≤
      ∫ z, |f z-g z| ∂(μ.prod ν) := by
  have hd : Integrable (fun z => f z-g z) (μ.prod ν) := hf.sub hg
  have hi₁ : Integrable (fun x => |(∫ y, f (x,y) ∂ν)-(∫ y, g (x,y) ∂ν)|) μ :=
    (hf.integral_prod_left.sub hg.integral_prod_left).abs
  have hi₂ : Integrable (fun x => ∫ y, |f (x,y)-g (x,y)| ∂ν) μ := hd.abs.integral_prod_left
  have hh := integral_mono_ae hi₁ hi₂ (by
    filter_upwards [hf.prod_right_ae,hg.prod_right_ae] with x hx hy
    rw [← integral_sub hx hy]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => f (x,y)-g (x,y)))
  have hda : Integrable (fun z => |f z-g z|) (μ.prod ν) := hd.abs
  rw [integral_prod _ hda]
  exact hh

theorem marginal_L1_tendsto (fn : ℕ → X × Y → ℝ) (f : X × Y → ℝ)
    (hfn : ∀ n, Integrable (fn n) (μ.prod ν)) (hf : Integrable f (μ.prod ν))
    (ht : Tendsto (fun n => ∫ z, |fn n z-f z| ∂(μ.prod ν)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |(∫ y, fn n (x,y) ∂ν)-(∫ y, f (x,y) ∂ν)| ∂μ) atTop (𝓝 0) :=
  squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _))
    (fun n => marginal_L1_contraction (fn n) f (hfn n) hf) ht


/-- The a.e. subsequence used for conditional moments is extracted from L¹,
rather than being an additional convergence assumption. -/
theorem exists_subsequence_ae_of_L1 {Z : Type*} [MeasurableSpace Z] {κ : Measure Z}
    (fn : ℕ → Z → ℝ) (f : Z → ℝ)
    (hfn : ∀ n, Integrable (fn n) κ) (hf : Integrable f κ)
    (ht : Tendsto (fun n => ∫ z, |fn n z-f z| ∂κ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ z ∂κ, Tendsto (fun n => fn (ns n) z) atTop (𝓝 (f z)) := by
  have he (n : ℕ) : eLpNorm (fn n-f) 1 κ = ENNReal.ofReal (∫ z, |fn n z-f z| ∂κ) := by
    have hi : Integrable (fun z => fn n z-f z) κ := (hfn n).sub hf
    change eLpNorm (fun z => fn n z-f z) 1 κ = _
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    rfl
  have hnorm : Tendsto (fun n => eLpNorm (fn n-f) 1 κ) atTop (𝓝 0) := by
    simp_rw [he]
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  exact (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ENNReal) ≠ 0) hnorm).exists_seq_tendsto_ae

/-- In particular every L¹-converging weighted joint density gives an a.e.
subsequence of its factor integrals, with the genuine marginal as limit. -/
theorem weighted_marginal_ae_subsequence (fn : ℕ → X × Y → ℝ) (f : X × Y → ℝ)
    (hfn : ∀ n, Integrable (fn n) (μ.prod ν)) (hf : Integrable f (μ.prod ν))
    (ht : Tendsto (fun n => ∫ z, |fn n z-f z| ∂(μ.prod ν)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => ∫ y, fn (ns n) (x,y) ∂ν) atTop (𝓝 (∫ y, f (x,y) ∂ν)) :=
  exists_subsequence_ae_of_L1 (fun n x => ∫ y, fn n (x,y) ∂ν)
    (fun x => ∫ y, f (x,y) ∂ν) (fun n => (hfn n).integral_prod_left)
    hf.integral_prod_left (marginal_L1_tendsto fn f hfn hf ht)

end
end LSV
