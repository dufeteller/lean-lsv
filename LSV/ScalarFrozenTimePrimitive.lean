import LSV.ScalarFrozenVarianceTime
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Smooth composition with the frozen variance is absolutely continuous
on every interval separated from the terminal time. The positive compact
range, and the Lipschitz bound used for composition, are derived. -/
theorem scalarFrozenVariance_contDiff_comp_ac
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (r b t y lo hi : ℝ)
    (hrb : r≤b) (hbt : b<t) (hlo : 0<lo)
    (hb : ∀ u∈Icc r t,lo≤a (u,y) ∧ a (u,y)≤hi)
    (F : ℝ → ℝ) (hF : ContDiffOn ℝ 1 F (Ioi 0)) :
    AbsolutelyContinuousOnInterval (fun s => F (scalarFrozenVariance a s t y)) r b := by
  let m := lo*(t-b)
  let M := hi*(t-r)
  have hm : 0<m := mul_pos hlo (sub_pos.mpr hbt)
  have hhi : 0≤hi := hlo.le.trans ((hb r ⟨le_rfl,hrb.trans hbt.le⟩).1.trans
    (hb r ⟨le_rfl,hrb.trans hbt.le⟩).2)
  have hmap : MapsTo (fun s => scalarFrozenVariance a s t y) (uIcc r b) (Icc m M) := by
    intro s hs
    rw [uIcc_of_le hrb] at hs
    have hA := scalarFrozenVariance_bounds a ha s t y lo hi (hs.2.trans hbt.le)
      (fun u hu => hb u ⟨hs.1.trans hu.1,hu.2⟩)
    exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left hs.2 t) hlo.le).trans hA.1,
      hA.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 t) hhi)⟩
  have hFc : ContDiffOn ℝ 1 F (Icc m M) := hF.mono
    (fun z hz => hm.trans_le hz.1)
  obtain ⟨C,hC⟩ := hFc.exists_lipschitzOnWith (by norm_num) (convex_Icc m M) isCompact_Icc
  have hAac := scalarFrozenVariance_left_absolutelyContinuous a ha r t y lo hi
    (hrb.trans hbt.le) hb
  have hsub : uIcc r b⊆uIcc r t := by
    rw [uIcc_of_le hrb,uIcc_of_le (hrb.trans hbt.le)]
    exact Icc_subset_Icc_right hbt.le
  exact hC.comp_absolutelyContinuousOnInterval hmap (hAac.mono hsub)

/-- Actual primitive identity for a smooth function of the integrated
variance. This supplies time-dependent weak tests without imposing time
continuity on a or presupposing a primitive formula for the Gaussian jets. -/
theorem scalarFrozenVariance_contDiff_comp_primitive
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (r b t y lo hi : ℝ)
    (hrb : r≤b) (hbt : b<t) (hlo : 0<lo)
    (hb : ∀ u∈Icc r t,lo≤a (u,y) ∧ a (u,y)≤hi)
    (F : ℝ → ℝ) (hF : ContDiffOn ℝ 1 F (Ioi 0)) :
    F (scalarFrozenVariance a b t y)=F (scalarFrozenVariance a r t y)+
      ∫ s in r..b,(-a (s,y))*deriv F (scalarFrozenVariance a s t y) := by
  have hAC := scalarFrozenVariance_contDiff_comp_ac a ha r b t y lo hi hrb hbt hlo hb F hF
  have hD := scalarFrozenVariance_left_hasDerivAt_ae a ha r t y lo hi (hrb.trans hbt.le) hb
  have he : (∫ s in r..b,deriv (fun u => F (scalarFrozenVariance a u t y)) s)=
      ∫ s in r..b,(-a (s,y))*deriv F (scalarFrozenVariance a s t y) := by
    apply intervalIntegral.integral_congr_ae_restrict
    have hsub : uIoc r b⊆Icc r t := by
      rw [uIoc_of_le hrb]
      exact fun z hz => ⟨hz.1.le,hz.2.trans hbt.le⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hD,
      ae_restrict_mem measurableSet_uIoc] with s hs hsm
    have hst : s∈Icc r t := hsub hsm
    have hslt : s<t := by
      rw [uIoc_of_le hrb] at hsm
      exact hsm.2.trans_lt hbt
    have hAp := scalarFrozenVariance_pos a ha s t y lo hi hslt hlo
      (fun u hu => hb u ⟨hst.1.trans hu.1,hu.2⟩)
    have hFd := (hF.differentiableOn (by norm_num) _ (show scalarFrozenVariance a s t y∈Ioi 0 from hAp)).differentiableAt
      (isOpen_Ioi.mem_nhds hAp)
    have hd := hFd.hasDerivAt.comp s hs
    simpa only [Function.comp_def,mul_comm] using hd.deriv
  have hh := hAC.integral_deriv_eq_sub
  rw [he] at hh
  linarith

end
end LSV
