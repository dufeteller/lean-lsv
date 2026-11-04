import LSV.LocalScalarSourceBudget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Exponential composition is derived by a compact-range Lipschitz bound,
not assumed as an additional regularity property of an entropy transform. -/
theorem absolutelyContinuous_exp {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b := by
  obtain ⟨C,hC⟩ := hf.exists_bound
  obtain ⟨K,hK⟩ := (Real.contDiff_exp : ContDiff ℝ 1 Real.exp).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-C) C) isCompact_Icc
  have hm : MapsTo f (uIcc a b) (Icc (-C) C) := by
    intro t ht
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hC t ht)
  exact hK.comp_absolutelyContinuousOnInterval hm hf
end
end LSV
