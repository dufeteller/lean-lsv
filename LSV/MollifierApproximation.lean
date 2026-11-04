import LSV.WeightedProducts
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology Convolution ContDiff
namespace LSV
noncomputable section

/-- Scheffe's argument in real L¹, valid on an infinite measure space. -/
theorem nonnegative_L1_of_mass_convergence {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (fn : ℕ → Ω → ℝ) (f : Ω → ℝ)
    (hfn : ∀ n, Integrable (fn n) μ) (hf : Integrable f μ)
    (hfn0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ fn n x) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    (hm : Tendsto (fun n => ∫ x, fn n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ))) :
    Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0) := by
  have hi (n : ℕ) : Integrable (fun x => min (fn n x) (f x)) μ := by
    apply hf.mono' ((hfn n).aemeasurable.min hf.aemeasurable).aestronglyMeasurable
    filter_upwards [hfn0 n,hf0] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
    exact min_le_right _ _
  have hc := tendsto_integral_of_dominated_convergence (μ := μ) (fun x => f x)
    (fun n => (hi n).aestronglyMeasurable) hf
    (fun n => by
      filter_upwards [hfn0 n,hf0] with x hx hy
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
      exact min_le_right _ _)
    (by
      filter_upwards [ht] with x hx
      simpa using hx.min (tendsto_const_nhds (x := f x)))
  have he (n : ℕ) : (∫ x, |fn n x-f x| ∂μ) =
      (∫ x, fn n x ∂μ)+(∫ x, f x ∂μ)-2*(∫ x, min (fn n x) (f x) ∂μ) := by
    have hd := integral_sub (show Integrable (fun x => fn n x+f x) μ from (hfn n).add hf)
      (show Integrable (fun x => 2*min (fn n x) (f x)) μ from (hi n).const_mul 2)
    rw [integral_add (hfn n) hf, integral_const_mul] at hd
    rw [← hd]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change |fn n x-f x| = fn n x+f x-2*min (fn n x) (f x)
      by_cases hx : fn n x ≤ f x
      · rw [min_eq_left hx, abs_of_nonpos (sub_nonpos.mpr hx)]; ring
      · rw [min_eq_right (le_of_not_ge hx), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]; ring)
  have h := (hm.add (tendsto_const_nhds (x := ∫ x, f x ∂μ))).sub (hc.const_mul 2)
  have hz : (∫ x, f x ∂μ)+(∫ x, f x ∂μ)-2*(∫ x, f x ∂μ) = 0 := by ring
  simpa only [← he, hz] using h

/-- A concrete sequence of positive normalized smooth kernels. -/
def lsvMollifierBump (n : ℕ) : ContDiffBump (0 : ℝ × ℝ) where
  rIn := 1/(2*((n : ℝ)+1))
  rOut := 1/((n : ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : 0 < (n : ℝ)+1 := by positivity
    apply (div_lt_div_iff₀ (by positivity : 0 < 2*((n : ℝ)+1)) hn).mpr
    nlinarith

def lsvKernel (n : ℕ) : (ℝ × ℝ) → ℝ := (lsvMollifierBump n).normed volume

def lsvMollify (n : ℕ) (f : (ℝ × ℝ) → ℝ) : (ℝ × ℝ) → ℝ :=
  lsvKernel n ⋆[lsmul ℝ ℝ, volume] f

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

theorem lsvKernel_smooth (n : ℕ) : ContDiff ℝ ∞ (lsvKernel n) :=
  (lsvMollifierBump n).contDiff_normed

theorem lsvKernel_compact (n : ℕ) : HasCompactSupport (lsvKernel n) :=
  (lsvMollifierBump n).hasCompactSupport_normed

theorem lsvKernel_integrable (n : ℕ) : Integrable (lsvKernel n) volume :=
  (lsvMollifierBump n).integrable_normed

theorem lsvKernel_nonneg (n : ℕ) (z : ℝ × ℝ) : 0 ≤ lsvKernel n z :=
  (lsvMollifierBump n).nonneg_normed z

theorem lsvKernel_mass (n : ℕ) : (∫ z, lsvKernel n z) = 1 :=
  (lsvMollifierBump n).integral_normed

theorem lsvMollify_smooth (n : ℕ) (f : (ℝ × ℝ) → ℝ) (hf : Integrable f volume) :
    ContDiff ℝ ∞ (lsvMollify n f) :=
  (lsvKernel_compact n).contDiff_convolution_left (lsmul ℝ ℝ) (lsvKernel_smooth n) hf.locallyIntegrable

theorem lsvMollify_integrable (n : ℕ) (f : (ℝ × ℝ) → ℝ) (hf : Integrable f volume) :
    Integrable (lsvMollify n f) volume :=
  (lsvKernel_integrable n).integrable_convolution (lsmul ℝ ℝ) hf

theorem lsvMollify_mass (n : ℕ) (f : (ℝ × ℝ) → ℝ) (hf : Integrable f volume) :
    (∫ z, lsvMollify n f z) = ∫ z, f z := by
  rw [lsvMollify, integral_convolution (lsmul ℝ ℝ) (lsvKernel_integrable n) hf,lsvKernel_mass]
  simp

theorem lsvMollify_nonneg (n : ℕ) (f : (ℝ × ℝ) → ℝ)
    (hf : ∀ᵐ z ∂volume, 0 ≤ f z) (z : ℝ × ℝ) : 0 ≤ lsvMollify n f z := by
  rw [lsvMollify,convolution_lsmul_swap]
  apply integral_nonneg_of_ae
  filter_upwards [hf] with t ht
  exact mul_nonneg (lsvKernel_nonneg n (z-t)) ht

theorem lsvMollify_ae_tendsto (f : (ℝ × ℝ) → ℝ) (hf : Integrable f volume) :
    ∀ᵐ z ∂volume, Tendsto (fun n => lsvMollify n f z) atTop (𝓝 (f z)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := lsvMollifierBump) (K := 2) ?_ ?_ hf.locallyIntegrable
  · change Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Eventually.of_forall (fun n => by
      change 1/((n : ℝ)+1) ≤ 2*(1/(2*((n : ℝ)+1)))
      have hn : (n : ℝ)+1 ≠ 0 := by positivity
      field_simp
      <;> norm_num)

theorem lsvMollify_L1_nonneg (f : (ℝ × ℝ) → ℝ) (hf : Integrable f volume)
    (hf0 : ∀ᵐ z ∂volume, 0 ≤ f z) :
    Tendsto (fun n => ∫ z, |lsvMollify n f z-f z|) atTop (𝓝 0) := by
  apply nonnegative_L1_of_mass_convergence (fun n => lsvMollify n f) f
    (fun n => lsvMollify_integrable n f hf) hf
    (fun n => ae_of_all _ (lsvMollify_nonneg n f hf0)) hf0 (lsvMollify_ae_tendsto f hf)
  simpa only [lsvMollify_mass _ f hf] using (tendsto_const_nhds (x := ∫ z, f z))
/-- Normalized mollification is linear, with all integrability checked. -/
theorem lsvMollify_sub (n : ℕ) (f g : (ℝ × ℝ) → ℝ)
    (hf : Integrable f volume) (hg : Integrable g volume) :
    lsvMollify n (fun z => f z-g z) = fun z => lsvMollify n f z-lsvMollify n g z := by
  funext z
  have hif := ((lsvKernel_compact n).convolutionExists_left (lsmul ℝ ℝ)
    (lsvKernel_smooth n).continuous hf.locallyIntegrable z).integrable_swap
  have hig := ((lsvKernel_compact n).convolutionExists_left (lsmul ℝ ℝ)
    (lsvKernel_smooth n).continuous hg.locallyIntegrable z).integrable_swap
  simp only [lsvMollify, convolution_lsmul_swap, smul_eq_mul]
  simp_rw [mul_sub]
  exact integral_sub hif hig

/-- Strong L¹ approximation of arbitrary signed integrable functions.
The positive/negative splitting is constructed, not a positivity assumption
on the weak derivative to which this result will be applied. -/
theorem lsvMollify_L1 (f : (ℝ × ℝ) → ℝ) (hf : Integrable f volume) :
    Tendsto (fun n => ∫ z, |lsvMollify n f z-f z|) atTop (𝓝 0) := by
  let fp := fun z => max (f z) 0
  let fm := fun z => max (-f z) 0
  have hfp : Integrable fp volume := by
    apply hf.abs.mono' (hf.aemeasurable.max aemeasurable_const).aestronglyMeasurable
    exact ae_of_all _ (fun z => by
      dsimp [fp]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hfm : Integrable fm volume := by
    apply hf.abs.mono' (hf.aemeasurable.neg.max aemeasurable_const).aestronglyMeasurable
    exact ae_of_all _ (fun z => by
      dsimp [fm]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have he : f = fun z => fp z-fm z := by
    funext z
    dsimp [fp,fm]
    by_cases hz : 0 ≤ f z
    · rw [max_eq_left hz, max_eq_right (by linarith : -f z ≤ 0)]; ring
    · rw [max_eq_right (le_of_not_ge hz), max_eq_left (by linarith : 0 ≤ -f z)]; ring
  have ht1 := lsvMollify_L1_nonneg fp hfp (ae_of_all _ (fun z => le_max_right _ _))
  have ht2 := lsvMollify_L1_nonneg fm hfm (ae_of_all _ (fun z => le_max_right _ _))
  apply squeeze_zero (fun n => integral_nonneg (fun z => abs_nonneg _))
    (fun n => ?_) (by simpa using ht1.add ht2)
  have hi1 : Integrable (fun z => |lsvMollify n fp z-fp z|) volume :=
    ((lsvMollify_integrable n fp hfp).sub hfp).abs
  have hi2 : Integrable (fun z => |lsvMollify n fm z-fm z|) volume :=
    ((lsvMollify_integrable n fm hfm).sub hfm).abs
  rw [← integral_add hi1 hi2]
  apply integral_mono ((lsvMollify_integrable n f hf).sub hf).abs
    (((lsvMollify_integrable n fp hfp).sub hfp).abs.add ((lsvMollify_integrable n fm hfm).sub hfm).abs)
  intro z
  simp only [Pi.add_apply, Pi.sub_apply]
  have hz : lsvMollify n f z-f z =
      (lsvMollify n fp z-fp z)-(lsvMollify n fm z-fm z) := by
    rw [he,lsvMollify_sub n fp fm hfp hfm]
    ring
  rw [hz]
  exact abs_sub _ _

end
end LSV
