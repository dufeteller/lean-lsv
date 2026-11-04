import LSV.ScalarGaussianTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Integrated variance of the coefficient frozen at the starting point.
Only measurability in time is used in this construction. -/
def scalarFrozenVariance (a : ℝ × ℝ → ℝ) (s t x : ℝ) : ℝ :=
  ∫ u in s..t, a (u,x)

/-- The forward Gaussian frozen at x, with drift minus half its variance.
This is an explicitly constructed comparison kernel, not a fundamental
solution of the variable-coefficient equation. -/
def scalarFrozenGaussian (a : ℝ × ℝ → ℝ) (s t x y : ℝ) : ℝ :=
  gaussianPDFReal (x-scalarFrozenVariance a s t x/2)
    (Real.toNNReal (scalarFrozenVariance a s t x)) y

theorem scalarFrozenVariance_intervalIntegrable (a : ℝ × ℝ → ℝ)
    (ha : Measurable a) (s t x lo hi : ℝ) (hst : s≤t)
    (hb : ∀ u∈Icc s t, lo≤a (u,x) ∧ a (u,x)≤hi) :
    IntervalIntegrable (fun u=>a (u,x)) volume s t := by
  apply intervalIntegrable_iff_integrableOn_Ioc_of_le hst |>.mpr
  apply (integrable_const (|lo|+|hi|)).mono'
    ((ha.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  obtain ⟨hl,hh⟩ := hb u ⟨hu.1.le,hu.2⟩
  change |a (u,x)|≤|lo|+|hi|
  exact abs_le.mpr ⟨by linarith [neg_abs_le lo,abs_nonneg hi],
    by linarith [le_abs_self hi,abs_nonneg lo]⟩

/-- The constants of ellipticity survive exact integration in time. -/
theorem scalarFrozenVariance_bounds (a : ℝ × ℝ → ℝ)
    (ha : Measurable a) (s t x lo hi : ℝ) (hst : s≤t)
    (hb : ∀ u∈Icc s t, lo≤a (u,x) ∧ a (u,x)≤hi) :
    lo*(t-s)≤scalarFrozenVariance a s t x ∧
      scalarFrozenVariance a s t x≤hi*(t-s) := by
  have hiA := scalarFrozenVariance_intervalIntegrable a ha s t x lo hi hst hb
  have hl := intervalIntegral.integral_mono_on hst
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>lo) volume s t) hiA
    (fun u hu=>(hb u hu).1)
  have hh := intervalIntegral.integral_mono_on hst hiA
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>hi) volume s t)
    (fun u hu=>(hb u hu).2)
  simpa only [scalarFrozenVariance,intervalIntegral.integral_const,smul_eq_mul,mul_comm]
    using And.intro hl hh

theorem scalarFrozenVariance_pos (a : ℝ × ℝ → ℝ)
    (ha : Measurable a) (s t x lo hi : ℝ) (hst : s<t) (hlo : 0<lo)
    (hb : ∀ u∈Icc s t, lo≤a (u,x) ∧ a (u,x)≤hi) :
    0<scalarFrozenVariance a s t x :=
  (mul_pos hlo (sub_pos.mpr hst)).trans_le
    (scalarFrozenVariance_bounds a ha s t x lo hi hst.le hb).1

theorem scalarFrozenVariance_measurable (a : ℝ × ℝ → ℝ)
    (ha : Measurable a) (s t : ℝ) (hst : s≤t) :
    Measurable (scalarFrozenVariance a s t) := by
  have he : scalarFrozenVariance a s t=
      fun x=>∫ u,a (u,x) ∂volume.restrict (Ioc s t) := by
    funext x
    exact intervalIntegral.integral_of_le hst
  rw [he]
  exact (ha.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable

theorem scalarFrozenGaussian_measurable (a : ℝ × ℝ → ℝ)
    (ha : Measurable a) (s t : ℝ) (hst : s≤t) :
    Measurable (fun xy : ℝ × ℝ=>scalarFrozenGaussian a s t xy.1 xy.2) := by
  have hA : Measurable (fun xy : ℝ × ℝ=>scalarFrozenVariance a s t xy.1) :=
    (scalarFrozenVariance_measurable a ha s t hst).comp measurable_fst
  exact measurable_uncurry_gaussianPDFReal.comp
    ((measurable_fst.sub (hA.div_const 2)).prodMk (hA.real_toNNReal.prodMk measurable_snd))

theorem scalarFrozenGaussian_nonnegative (a : ℝ × ℝ → ℝ) (s t x y : ℝ) :
    0≤scalarFrozenGaussian a s t x y := gaussianPDFReal_nonneg _ _ _

theorem scalarFrozenGaussian_positive (a : ℝ × ℝ → ℝ) (s t x y : ℝ)
    (hA : 0<scalarFrozenVariance a s t x) :
    0<scalarFrozenGaussian a s t x y := by
  apply gaussianPDFReal_pos
  exact ne_of_gt (Real.toNNReal_pos.mpr hA)

theorem scalarFrozenGaussian_integrable (a : ℝ × ℝ → ℝ) (s t x : ℝ) :
    Integrable (scalarFrozenGaussian a s t x) := integrable_gaussianPDFReal _ _

theorem scalarFrozenGaussian_mass (a : ℝ × ℝ → ℝ) (s t x : ℝ)
    (hA : 0<scalarFrozenVariance a s t x) :
    (∫ y,scalarFrozenGaussian a s t x y)=1 :=
  integral_gaussianPDFReal_eq_one _ (ne_of_gt (Real.toNNReal_pos.mpr hA))

/-- Uniform on-diagonal-size upper estimate for the explicit frozen kernel. -/
theorem scalarFrozenGaussian_upper (a : ℝ × ℝ → ℝ)
    (ha : Measurable a) (s t x y lo hi : ℝ) (hst : s<t) (hlo : 0<lo)
    (hb : ∀ u∈Icc s t, lo≤a (u,x) ∧ a (u,x)≤hi) :
    scalarFrozenGaussian a s t x y≤1/Real.sqrt (2*Real.pi*(lo*(t-s))) := by
  have hA := scalarFrozenVariance_pos a ha s t x lo hi hst hlo hb
  apply gaussianPDFReal_uniform_bound _ _ _ (mul_pos hlo (sub_pos.mpr hst))
  simpa only [Real.coe_toNNReal _ hA.le] using
    (scalarFrozenVariance_bounds a ha s t x lo hi hst.le hb).1

end
end LSV
