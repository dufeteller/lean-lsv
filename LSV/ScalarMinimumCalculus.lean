import LSV.ScalarClassicalEndpointEquation
import Mathlib.Analysis.Calculus.DerivativeTest

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Necessary second-order condition, obtained from the verified second
derivative test and locality of derivatives. -/
theorem scalar_second_derivative_nonnegative_at_minimum
    (f : ℝ → ℝ) (x : ℝ) (hc : ContinuousAt f x) (hm : IsLocalMin f x) :
    0≤deriv (deriv f) x := by
  by_contra h
  have hn : deriv (deriv f) x<0 := lt_of_not_ge h
  have hx := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hm,hx] with y hy hz using le_antisymm hz hy
  have hz := he.deriv.deriv_eq
  simp only [deriv_const',deriv_const] at hz
  linarith

/-- At a minimum over the past, the left derivative is nonpositive. -/
theorem scalar_past_minimum_derivative_nonpositive
    (f : ℝ → ℝ) (T t v : ℝ) (ht : 0<t) (htT : t≤T)
    (hd : HasDerivWithinAt f v (Icc 0 T) t)
    (hm : ∀ s∈Icc 0 t, f t≤f s) : v≤0 := by
  have hsub : ∀ᶠ s in 𝓝[<] t, s∈Icc 0 T := by
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs using ⟨hs.1.le,hs.2.le.trans htT⟩
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (show 𝓝[<] t≤𝓝[Icc 0 T \ {t}] t from
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
        filter_upwards [hsub,self_mem_nhdsWithin] with s hs hst
        exact ⟨hs,by simpa using (ne_of_lt hst)⟩)))
  apply le_of_tendsto hslope
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  change (s-t)⁻¹ * (f s-f t)≤0
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_nonpos.mpr hs.2.le))
    (sub_nonneg.mpr (hm s ⟨hs.1.le,hs.2.le⟩))

end
end LSV
