import LSV.GaussianSignedKernelContinuity
import LSV.GaussianSignedPicardSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem signedParabolicPicard_continuous_spatial
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B) (hHb : HasGaussianKernelBound H T c (1/2) C)
    (hGc : HasSpatialContinuousKernel G T) (hHc : HasSpatialContinuousKernel H T) (n : ℕ) :
    HasSpatialContinuousKernel (signedParabolicPicard G H n) T := by
  induction n with
  | zero => exact hGc
  | succ n ih =>
    exact signedParabolicConvolution_continuous_spatial _ _
      (signedParabolicPicard_measurable G H hG hH n) hH T c ((n:ℝ)/2+1) (1/2) (B*C^n) C
      hc (by positivity) (by norm_num) (mul_nonneg hB (pow_nonneg hC _)) hC
      (signedParabolicPicard_bound G H hG hH T c B C hc hB hC hGb hHb n) hHb ih hHc

/-- A summable majorant independent of both spatial endpoints. It controls the
actual Picard terms, not a different formal series. -/
theorem signedParabolicPicard_uniform_spatial_budget
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B) (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    ∃ U : ℕ→ℝ,Summable U ∧ ∀n,∀xy : ℝ × ℝ,‖signedParabolicPicard G H n ((s,t),xy)‖≤U n := by
  have htime : Summable (fun n : ℕ=>C^n*gaussianTimeKernel ((n:ℝ)/2+1) (t-s)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add,Nat.cast_one] using
      gaussianTime_correction_series_summable C (t-s) (sub_pos.mpr hst)
  let U := fun n : ℕ=>B*(C^n*gaussianTimeKernel ((n:ℝ)/2+1) (t-s))*(Real.sqrt (2*Real.pi*(c*(t-s))))⁻¹
  refine ⟨U,(htime.mul_left B).mul_right _,?_⟩
  intro n xy
  have hbound := signedParabolicPicard_bound G H hG hH T c B C hc hB hC hGb hHb n s t hs hst ht xy.1 xy.2
  have hp := LSV.gaussianPDFReal_uniform_bound 0 (Real.toNNReal (c*(t-s))) (c*(t-s))
    (mul_pos hc (sub_pos.mpr hst)) (by rw [Real.coe_toNNReal _ (by positivity)]) (xy.1-xy.2)
  rw [← gaussianHeatKernel_eq_pdf _ _ (by positivity)] at hp
  have htime0 := (gaussianTimeKernel_pos ((n:ℝ)/2+1) (t-s) (by positivity) (sub_pos.mpr hst)).le
  have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg hB (pow_nonneg hC n)) htime0)
  rw [Real.norm_eq_abs]
  apply hbound.trans
  convert hh using 1 <;> simp only [gaussianSpaceTimeKernel,U,one_div] <;> ring

theorem signedPicardKernel_tendstoUniformly_spatial
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B) (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    TendstoUniformly (fun N (xy : ℝ × ℝ)=>∑n∈Finset.range N,signedParabolicPicard G H n ((s,t),xy))
      (fun xy=>signedPicardKernel G H ((s,t),xy)) atTop := by
  obtain ⟨U,hU,hbound⟩ := signedParabolicPicard_uniform_spatial_budget G H hG hH T c B C hc hB hC hGb hHb s t hs hst ht
  exact tendstoUniformly_tsum_nat hU hbound

/-- Joint spatial continuity of the genuinely summed Picard kernel follows
from proved convolution continuity and the uniform Gamma majorant. -/
theorem signedPicardKernel_continuous_spatial
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B) (hHb : HasGaussianKernelBound H T c (1/2) C)
    (hGc : HasSpatialContinuousKernel G T) (hHc : HasSpatialContinuousKernel H T) :
    HasSpatialContinuousKernel (signedPicardKernel G H) T := by
  intro s t hs hst ht
  obtain ⟨U,hU,hbound⟩ := signedParabolicPicard_uniform_spatial_budget G H hG hH T c B C hc hB hC hGb hHb s t hs hst ht
  exact continuous_tsum
    (fun n=>signedParabolicPicard_continuous_spatial G H hG hH T c B C hc hB hC hGb hHb hGc hHc n s t hs hst ht)
    hU hbound

end
end LSV
