import LSV.GaussianSignedKernelConvolution
import LSV.GaussianTimeConvolutionSmallTime

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The index counts one less than the number of defect kernels. -/
def signedParabolicIterate (H : SignedParabolicKernel) : ℕ → SignedParabolicKernel
  | 0 => H
  | n+1 => signedParabolicConvolution (signedParabolicIterate H n) H

theorem signedParabolicIterate_measurable (H : SignedParabolicKernel)
    (hH : Measurable H) (n : ℕ) : Measurable (signedParabolicIterate H n) := by
  induction n with
  | zero => exact hH
  | succ n hn => exact signedParabolicConvolution_measurable _ _ hn hH

/-- Actual signed iterates inherit the Gamma convolution majorant. -/
theorem signedParabolicIterate_bound (H : SignedParabolicKernel) (hH : Measurable H)
    (T c C : ℝ) (hc : 0<c) (hC : 0≤C)
    (hHb : HasGaussianKernelBound H T c (1/2) C) (n : ℕ) :
    HasGaussianKernelBound (signedParabolicIterate H n) T c (((n : ℝ)+1)/2) (C^(n+1)) := by
  induction n with
  | zero => simpa [signedParabolicIterate] using hHb
  | succ n hn =>
    intro s t hs hst ht x y
    have hh := (signedParabolicConvolution_bound _ _
      (signedParabolicIterate_measurable H hH n) hH T c (((n : ℝ)+1)/2) (1/2)
      (C^(n+1)) C hc (by positivity) (by norm_num) (pow_nonneg hC _) hC hn hHb
      s t x y hs hst ht).2
    have he : ((n : ℝ)+1)/2+1/2=(((n+1 : ℕ) : ℝ)+1)/2 := by push_cast; ring
    simpa only [signedParabolicIterate,he,pow_succ] using hh

/-- Every convolution defining an iterate is a genuinely integrable
space-time integral, not merely a value of the total Bochner integral. -/
theorem signedParabolicIterate_product_integrable
    (H : SignedParabolicKernel) (hH : Measurable H)
    (T c C : ℝ) (hc : 0<c) (hC : 0≤C)
    (hHb : HasGaussianKernelBound H T c (1/2) C) (n : ℕ)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Integrable (fun z : ℝ × ℝ=>signedParabolicIterate H n ((s,z.1),(x,z.2))*
      H ((z.1,t),(z.2,y))) ((volume.restrict (Ioc s t)).prod volume) :=
  (signedParabolicConvolution_bound _ _ (signedParabolicIterate_measurable H hH n) hH
    T c (((n : ℝ)+1)/2) (1/2) (C^(n+1)) C hc (by positivity) (by norm_num)
    (pow_nonneg hC _) hC (signedParabolicIterate_bound H hH T c C hc hC hHb n) hHb
    s t x y hs hst ht).1

/-- Absolute convergence of the actual signed defect series follows from
the Gamma series; no convergence hypothesis is used. -/
theorem signedParabolicIterate_summable
    (H : SignedParabolicKernel) (hH : Measurable H)
    (T c C : ℝ) (hc : 0<c) (hC : 0≤C)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Summable (fun n=>signedParabolicIterate H n ((s,t),(x,y))) := by
  have hh := (gaussianTime_half_series_summable C (t-s) (sub_pos.mpr hst)).mul_right
    (gaussianHeatKernel (c*(t-s)) (x-y))
  apply hh.of_norm_bounded
  intro n
  simpa only [Real.norm_eq_abs,gaussianSpaceTimeKernel,mul_assoc] using
    signedParabolicIterate_bound H hH T c C hc hC hHb n s t hs hst ht x y

/-- The correction to a leading Gaussian kernel. -/
def signedParabolicCorrection (G H : SignedParabolicKernel) (n : ℕ) : SignedParabolicKernel :=
  signedParabolicConvolution G (signedParabolicIterate H n)

theorem signedParabolicCorrection_measurable (G H : SignedParabolicKernel)
    (hG : Measurable G) (hH : Measurable H) (n : ℕ) :
    Measurable (signedParabolicCorrection G H n) :=
  signedParabolicConvolution_measurable G _ hG (signedParabolicIterate_measurable H hH n)

theorem signedParabolicCorrection_bound (G H : SignedParabolicKernel)
    (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C) (n : ℕ) :
    HasGaussianKernelBound (signedParabolicCorrection G H n) T c
      (((n : ℝ)+1)/2+1) (B*C^(n+1)) := by
  intro s t hs hst ht x y
  have hh := (signedParabolicConvolution_bound _ _ hG
    (signedParabolicIterate_measurable H hH n) T c 1 (((n : ℝ)+1)/2)
    B (C^(n+1)) hc (by norm_num) (by positivity) hB (pow_nonneg hC _)
    hGb (signedParabolicIterate_bound H hH T c C hc hC hHb n) s t x y hs hst ht).2
  simpa only [signedParabolicCorrection,add_comm] using hh

/-- Summability of the once-integrated Gamma series at any positive time. -/
theorem gaussianTime_correction_series_summable (c t : ℝ) (ht : 0<t) :
    Summable (fun n : ℕ=>c^(n+1)*gaussianTimeKernel (((n : ℝ)+1)/2+1) t) := by
  by_cases hc : c=0
  · simp [hc]
  have hh := ((summable_nat_add_iff 2).mpr
    (gaussianTime_half_series_summable c t ht)).mul_left (c^2)⁻¹
  convert hh using 1
  funext n
  have he : (((n+2 : ℕ) : ℝ)+1)/2=((n : ℝ)+1)/2+1 := by push_cast; ring
  rw [he]
  have hp : c^(n+2+1)=c^2*c^(n+1) := by rw [← pow_add]; congr 1; omega
  rw [hp]
  field_simp

theorem signedParabolicCorrection_summable (G H : SignedParabolicKernel)
    (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Summable (fun n=>signedParabolicCorrection G H n ((s,t),(x,y))) := by
  have hh := ((gaussianTime_correction_series_summable C (t-s) (sub_pos.mpr hst)).mul_right
    (gaussianHeatKernel (c*(t-s)) (x-y))).mul_left B
  apply hh.of_norm_bounded
  intro n
  simpa only [Real.norm_eq_abs,gaussianSpaceTimeKernel,mul_assoc] using
    signedParabolicCorrection_bound G H hG hH T c B C hc hB hC hGb hHb n s t hs hst ht x y

/-- Integrability of each leading-kernel correction follows from the
same Gaussian budgets as its pointwise bound. -/
theorem signedParabolicCorrection_product_integrable
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C) (n : ℕ)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Integrable (fun z : ℝ × ℝ=>G ((s,z.1),(x,z.2))*
      signedParabolicIterate H n ((z.1,t),(z.2,y)))
      ((volume.restrict (Ioc s t)).prod volume) :=
  (signedParabolicConvolution_bound _ _ hG (signedParabolicIterate_measurable H hH n)
    T c 1 (((n : ℝ)+1)/2) B (C^(n+1)) hc (by norm_num) (by positivity)
    hB (pow_nonneg hC _) hGb (signedParabolicIterate_bound H hH T c C hc hC hHb n)
    s t x y hs hst ht).1

/-- The sum of all absolute correction terms is O(sqrt(t-s)) relative
to the common Gaussian envelope. This is a bound on actual signed
convolutions, not on a separately postulated parametrix series. -/
theorem signedParabolicCorrection_small_time
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) (hτ : t-s≤1) :
    (∑' n,|signedParabolicCorrection G H n ((s,t),(x,y))|)≤
      B*gaussianTimeCorrectionBudget C*Real.sqrt (t-s)*gaussianHeatKernel (c*(t-s)) (x-y) := by
  have hsum := signedParabolicCorrection_summable G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht
  have htime := gaussianTimeCorrection_small_time C (t-s) (sub_pos.mpr hst) hτ
  rw [abs_of_nonneg hC] at htime
  let g := gaussianHeatKernel (c*(t-s)) (x-y)
  have hg : 0≤g := (gaussianHeatKernel_pos _ _ (mul_pos hc (sub_pos.mpr hst))).le
  have hmajor := (htime.1.mul_right g).mul_left B
  have hh := hsum.abs.tsum_le_tsum (fun n=>by
    simpa only [gaussianSpaceTimeKernel,mul_assoc] using
      signedParabolicCorrection_bound G H hG hH T c B C hc hB hC hGb hHb n s t hs hst ht x y) hmajor
  rw [tsum_mul_left,tsum_mul_right] at hh
  apply hh.trans
  have hr := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htime.2 hg) hB
  convert hr using 1 <;> ring

/-- The signed kernel defined by the absolutely convergent parametrix
series on the positive time triangle. Representation as a transition
kernel and positivity require the separate Duhamel argument. -/
def signedParametrixKernel (G H : SignedParabolicKernel) : SignedParabolicKernel :=
  fun q=>G q+∑' n,signedParabolicCorrection G H n q

theorem signedParametrixKernel_measurable (G H : SignedParabolicKernel)
    (hG : Measurable G) (hH : Measurable H) : Measurable (signedParametrixKernel G H) :=
  hG.add (Measurable.tsum (signedParabolicCorrection_measurable G H hG hH))

/-- Small-time distance of the signed parametrix kernel from its leading
term, with a constructed finite coefficient. -/
theorem signedParametrixKernel_small_time
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) (hτ : t-s≤1) :
    |signedParametrixKernel G H ((s,t),(x,y))-G ((s,t),(x,y))|≤
      B*gaussianTimeCorrectionBudget C*Real.sqrt (t-s)*gaussianHeatKernel (c*(t-s)) (x-y) := by
  have hh := norm_tsum_le_tsum_norm
    (signedParabolicCorrection_summable G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht).norm
  simpa only [signedParametrixKernel,add_sub_cancel_left,Real.norm_eq_abs] using
    hh.trans (signedParabolicCorrection_small_time G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht hτ)

end
end LSV
