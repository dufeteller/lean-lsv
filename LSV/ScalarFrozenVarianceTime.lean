import LSV.ScalarFrozenGaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The backward integrated variance is absolutely continuous even when
the coefficient is only Borel in time. -/
theorem scalarFrozenVariance_left_absolutelyContinuous
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (r t y lo hi : ℝ) (hrt : r≤t)
    (hb : ∀ u∈Icc r t,lo≤a (u,y) ∧ a (u,y)≤hi) :
    AbsolutelyContinuousOnInterval (fun s => scalarFrozenVariance a s t y) r t := by
  have hf := scalarFrozenVariance_intervalIntegrable a ha r t y lo hi hrt hb
  have hh := (hf.absolutelyContinuousOnInterval_intervalIntegral (c:=t)
    (by simp)).neg
  convert hh using 1
  funext s
  exact intervalIntegral.integral_symm t s

/-- A derivative in the lower time endpoint is a conclusion of Lebesgue
differentiation, not a time regularity assumption on the coefficient. -/
theorem scalarFrozenVariance_left_hasDerivAt_ae
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (r t y lo hi : ℝ) (hrt : r≤t)
    (hb : ∀ u∈Icc r t,lo≤a (u,y) ∧ a (u,y)≤hi) :
    ∀ᵐ s ∂volume.restrict (Icc r t),
      HasDerivAt (fun u => scalarFrozenVariance a u t y) (-a (s,y)) s := by
  have hf := scalarFrozenVariance_intervalIntegrable a ha r t y lo hi hrt hb
  have hd := hf.ae_hasDerivAt_integral.filter_mono
    (ae_restrict_le (μ:=volume) (s:=Icc r t))
  filter_upwards [hd,ae_restrict_mem measurableSet_Icc] with s hs hst
  have hsu : s∈uIcc r t := by simpa only [uIcc_of_le hrt] using hst
  have hh := (hs hsu t (by simp)).neg
  convert hh using 1
  funext u
  exact intervalIntegral.integral_symm t u

end
end LSV
