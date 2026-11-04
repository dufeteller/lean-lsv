import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Basic

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalar_integrated_equation_absolutelyContinuous
    (m g : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T)
    (hm : ∀ t ∈ Icc 0 T, m t = m 0 + ∫ s in 0..t, g s) :
    AbsolutelyContinuousOnInterval m 0 T := by
  have hP : AbsolutelyContinuousOnInterval (fun t => m 0+∫ s in 0..t,g s) 0 T :=
    (show ContDiff ℝ 1 (fun _ : ℝ => m 0) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval.add
      (hg.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  apply hP.congr
  intro t ht
  exact (hm t (by simpa only [uIcc_of_le hT] using ht)).symm

/-- A temporal product identity from integrated equations with merely L1
right-hand sides. Absolute continuity is a conclusion of the primitive
representation, not an added differentiability hypothesis. -/
theorem scalar_integrated_product_identity
    (m n g h : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) (hh : IntervalIntegrable h volume 0 T)
    (hm : ∀ t ∈ Icc 0 T, m t = m 0 + ∫ s in 0..t, g s)
    (hn : ∀ t ∈ Icc 0 T, n t = n 0 + ∫ s in 0..t, h s) :
    m T*n T-m 0*n 0 = ∫ t in 0..T, g t*n t+m t*h t := by
  let M := fun t => m 0 + ∫ s in 0..t, g s
  let N := fun t => n 0 + ∫ s in 0..t, h s
  have hzero : (0:ℝ) ∈ uIcc 0 T := by simp
  have hM : AbsolutelyContinuousOnInterval M 0 T :=
    (show ContDiff ℝ 1 (fun _ : ℝ => m 0) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval.add
      (hg.absolutelyContinuousOnInterval_intervalIntegral hzero)
  have hN : AbsolutelyContinuousOnInterval N 0 T :=
    (show ContDiff ℝ 1 (fun _ : ℝ => n 0) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval.add
      (hh.absolutelyContinuousOnInterval_intervalIntegral hzero)
  have hp := hM.integral_deriv_mul_eq_sub hN
  have he : (∫ t in 0..T, deriv M t*N t+M t*deriv N t) =
      ∫ t in 0..T, g t*n t+m t*h t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg.ae_hasDerivAt_integral, hh.ae_hasDerivAt_integral] with t hgt hht
    intro ht
    have htu := uIoc_subset_uIcc ht
    have htcc : t ∈ Icc 0 T := by simpa only [uIcc_of_le hT] using htu
    have hdM : HasDerivAt M (g t) t := (hgt htu 0 hzero).const_add (m 0)
    have hdN : HasDerivAt N (h t) t := (hht htu 0 hzero).const_add (n 0)
    rw [hdM.deriv, hdN.deriv]
    change g t*(n 0+∫ s in 0..t,h s)+(m 0+∫ s in 0..t,g s)*h t = _
    rw [← hm t htcc, ← hn t htcc]
  rw [he] at hp
  have hmT : M T = m T := (hm T ⟨hT,le_rfl⟩).symm
  have hnT : N T = n T := (hn T ⟨hT,le_rfl⟩).symm
  have hm0 : M 0 = m 0 := by simp [M]
  have hn0 : N 0 = n 0 := by simp [N]
  rw [hmT, hnT, hm0, hn0] at hp
  exact hp.symm

theorem scalar_integrated_square_identity
    (m g : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T)
    (hm : ∀ t ∈ Icc 0 T, m t = m 0 + ∫ s in 0..t, g s) :
    m T^2-m 0^2 = ∫ t in 0..T, 2*m t*g t := by
  have hh := scalar_integrated_product_identity m m g g T hT hg hg hm hm
  convert hh using 1
  · ring
  · congr 1
    funext t
    ring

end
end LSV
