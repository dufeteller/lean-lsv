import LSV.ScalarFrozenSignedParametrix

open MeasureTheory Set Filter
open scoped Topology NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A finite-horizon Gaussian budget, obtained from an actually summable
Gamma series at a fixed positive time larger than the horizon. -/
def gaussianTimeGlobalBudget (C T : ℝ) : ℝ :=
  1+∑' n : ℕ,|C|^(n+1)*gaussianTimeKernel (((n:ℝ)+1)/2+1) (1+|T|)

theorem gaussianTimeGlobalBudget_pos (C T : ℝ) : 0<gaussianTimeGlobalBudget C T := by
  have hnn : 0≤∑' n : ℕ,|C|^(n+1)*gaussianTimeKernel (((n:ℝ)+1)/2+1) (1+|T|) :=
    tsum_nonneg (fun n=>mul_nonneg (pow_nonneg (abs_nonneg _) _)
      (gaussianTimeKernel_pos _ _ (by positivity) (by positivity)).le)
  unfold gaussianTimeGlobalBudget
  linarith

theorem gaussianTimeKernel_mono_time (α s t : ℝ) (hα : 1≤α) (hs : 0≤s) (hst : s≤t) :
    gaussianTimeKernel α s≤gaussianTimeKernel α t := by
  unfold gaussianTimeKernel
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow hs hst (sub_nonneg.mpr hα))
    (Real.Gamma_pos_of_pos (by linarith)).le

/-- All iterated corrections have one common Gaussian envelope on a
finite horizon, not only for time increments at most one. -/
theorem signedParabolicPicard_global_tail_bound
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    (∑' n,|signedParabolicPicard G H (n+1) ((s,t),(x,y))|)≤
      B*(gaussianTimeGlobalBudget C T-1)*gaussianHeatKernel (c*(t-s)) (x-y) := by
  have hsum := signedParabolicPicard_tail_summable G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht
  let M := 1+|T|
  have hM : 0<M := by dsimp [M];positivity
  have hτM : t-s≤M := by dsimp [M];linarith [le_abs_self T]
  let g := gaussianHeatKernel (c*(t-s)) (x-y)
  have hg : 0≤g := (gaussianHeatKernel_pos _ _ (mul_pos hc (sub_pos.mpr hst))).le
  have hmajor := ((gaussianTime_correction_series_summable C M hM).mul_right g).mul_left B
  have hbound (n : ℕ) : |signedParabolicPicard G H (n+1) ((s,t),(x,y))|≤
      B*(C^(n+1)*gaussianTimeKernel (((n:ℝ)+1)/2+1) M*g) := by
    have hh := signedParabolicPicard_bound G H hG hH T c B C hc hB hC hGb hHb (n+1) s t hs hst ht x y
    simp only [gaussianSpaceTimeKernel,Nat.cast_add,Nat.cast_one] at hh
    apply hh.trans
    have hm := gaussianTimeKernel_mono_time (((n:ℝ)+1)/2+1) (t-s) M
      (by have hn := Nat.cast_nonneg (α:=ℝ) n;linarith) (sub_nonneg.mpr hst.le) hτM
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hg)
      (mul_nonneg hB (pow_nonneg hC _)) using 1 <;> dsimp only [g] <;> ring
  have hh := hsum.abs.tsum_le_tsum hbound hmajor
  rw [tsum_mul_left,tsum_mul_right] at hh
  simpa only [gaussianTimeGlobalBudget,abs_of_nonneg hC,add_sub_cancel_left,M,g,mul_assoc] using hh

/-- A Gaussian upper bound for the constructed signed series. It does not
presume that this series is already a probability transition density. -/
theorem signedPicardKernel_global_gaussian_bound
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C) :
    HasGaussianKernelBound (signedPicardKernel G H) T c 1 (B*gaussianTimeGlobalBudget C T) := by
  intro s t hs hst ht x y
  have hsum := signedParabolicPicard_summable G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht
  have he := hsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at he
  change G ((s,t),(x,y))+(∑' n,signedParabolicPicard G H (n+1) ((s,t),(x,y)))=
    signedPicardKernel G H ((s,t),(x,y)) at he
  have htail := norm_tsum_le_tsum_norm
    (signedParabolicPicard_tail_summable G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht).norm
  simp only [Real.norm_eq_abs] at htail
  have htb := signedParabolicPicard_global_tail_bound G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht
  have hlead := hGb s t hs hst ht x y
  simp only [gaussianSpaceTimeKernel,gaussianTimeKernel_one,one_mul] at hlead ⊢
  rw [← he]
  apply (abs_add_le _ _).trans
  have hh := add_le_add hlead (htail.trans htb)
  convert hh using 1 <;> ring

/-- Concrete finite-horizon Gaussian bound for the true signed series
assembled from the Borel coefficient and its proved defect estimates. -/
theorem scalarSignedParametrix_global_gaussian_bound
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo) (hhi : 0<hi)
    (hb : ∀ u∈Icc 0 T,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z))) :
    HasGaussianKernelBound (scalarSignedParametrix a) T (4*hi) 1
      (scalarFrozenLeadingBudget lo hi T*gaussianTimeGlobalBudget (scalarFrozenDefectBudget lo hi T K) T) :=
  signedPicardKernel_global_gaussian_bound _ _
    (scalarTerminalFrozenGaussian_joint_measurable a ha) (scalarTerminalDefect_joint_measurable a ha)
    T (4*hi) (scalarFrozenLeadingBudget lo hi T) (scalarFrozenDefectBudget lo hi T K)
    (by positivity) (scalarFrozenLeadingBudget_nonneg lo hi T) (scalarFrozenDefectBudget_nonneg lo hi T K)
    (scalarFrozenSignedKernel_gaussian_bound a ha lo hi T hlo hb)
    (scalarFrozenSignedDefect_gaussian_bound a ha lo hi T hlo hb K hK)

end
end LSV
