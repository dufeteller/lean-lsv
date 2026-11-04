import LSV.GaussianSignedParametrixSeries

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Direct Duhamel iteration. No associativity of kernel convolutions is
needed to define or estimate this family. -/
def signedParabolicPicard (G H : SignedParabolicKernel) : ℕ → SignedParabolicKernel
  | 0 => G
  | n+1 => signedParabolicConvolution (signedParabolicPicard G H n) H

theorem signedParabolicPicard_measurable (G H : SignedParabolicKernel)
    (hG : Measurable G) (hH : Measurable H) (n : ℕ) :
    Measurable (signedParabolicPicard G H n) := by
  induction n with
  | zero => exact hG
  | succ n hn => exact signedParabolicConvolution_measurable _ _ hn hH

theorem signedParabolicPicard_bound (G H : SignedParabolicKernel)
    (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C) (n : ℕ) :
    HasGaussianKernelBound (signedParabolicPicard G H n) T c
      ((n : ℝ)/2+1) (B*C^n) := by
  induction n with
  | zero => simpa [signedParabolicPicard] using hGb
  | succ n hn =>
    intro s t hs hst ht x y
    have hh := (signedParabolicConvolution_bound _ _
      (signedParabolicPicard_measurable G H hG hH n) hH T c ((n : ℝ)/2+1) (1/2)
      (B*C^n) C hc (by positivity) (by norm_num) (mul_nonneg hB (pow_nonneg hC _)) hC hn hHb
      s t x y hs hst ht).2
    have he : (n : ℝ)/2+1+1/2=((n+1 : ℕ) : ℝ)/2+1 := by push_cast; ring
    simpa only [signedParabolicPicard,he,pow_succ,mul_assoc] using hh

theorem signedParabolicPicard_product_integrable
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C) (n : ℕ)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Integrable (fun z : ℝ × ℝ=>signedParabolicPicard G H n ((s,z.1),(x,z.2))*
      H ((z.1,t),(z.2,y))) ((volume.restrict (Ioc s t)).prod volume) :=
  (signedParabolicConvolution_bound _ _ (signedParabolicPicard_measurable G H hG hH n) hH
    T c ((n : ℝ)/2+1) (1/2) (B*C^n) C hc (by positivity) (by norm_num)
    (mul_nonneg hB (pow_nonneg hC _)) hC
    (signedParabolicPicard_bound G H hG hH T c B C hc hB hC hGb hHb n) hHb
    s t x y hs hst ht).1

theorem signedParabolicPicard_tail_summable
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Summable (fun n=>signedParabolicPicard G H (n+1) ((s,t),(x,y))) := by
  have hh := ((gaussianTime_correction_series_summable C (t-s) (sub_pos.mpr hst)).mul_right
    (gaussianHeatKernel (c*(t-s)) (x-y))).mul_left B
  apply hh.of_norm_bounded
  intro n
  simpa only [Real.norm_eq_abs,gaussianSpaceTimeKernel,mul_assoc,Nat.cast_add,Nat.cast_one] using
    signedParabolicPicard_bound G H hG hH T c B C hc hB hC hGb hHb (n+1) s t hs hst ht x y

theorem signedParabolicPicard_summable
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Summable (fun n=>signedParabolicPicard G H n ((s,t),(x,y))) :=
  (summable_nat_add_iff 1).mp
    (signedParabolicPicard_tail_summable G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht)

def signedPicardKernel (G H : SignedParabolicKernel) : SignedParabolicKernel :=
  fun q=>∑' n,signedParabolicPicard G H n q

theorem signedPicardKernel_measurable (G H : SignedParabolicKernel)
    (hG : Measurable G) (hH : Measurable H) : Measurable (signedPicardKernel G H) :=
  Measurable.tsum (signedParabolicPicard_measurable G H hG hH)

theorem signedParabolicPicard_small_time
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) (hτ : t-s≤1) :
    (∑' n,|signedParabolicPicard G H (n+1) ((s,t),(x,y))|)≤
      B*gaussianTimeCorrectionBudget C*Real.sqrt (t-s)*gaussianHeatKernel (c*(t-s)) (x-y) := by
  have hsum := signedParabolicPicard_tail_summable G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht
  have htime := gaussianTimeCorrection_small_time C (t-s) (sub_pos.mpr hst) hτ
  rw [abs_of_nonneg hC] at htime
  let g := gaussianHeatKernel (c*(t-s)) (x-y)
  have hg : 0≤g := (gaussianHeatKernel_pos _ _ (mul_pos hc (sub_pos.mpr hst))).le
  have hmajor := (htime.1.mul_right g).mul_left B
  have hh := hsum.abs.tsum_le_tsum (fun n=>by
    simpa only [gaussianSpaceTimeKernel,mul_assoc,Nat.cast_add,Nat.cast_one] using
      signedParabolicPicard_bound G H hG hH T c B C hc hB hC hGb hHb (n+1) s t hs hst ht x y) hmajor
  rw [tsum_mul_left,tsum_mul_right] at hh
  apply hh.trans
  have hr := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htime.2 hg) hB
  convert hr using 1 <;> ring

theorem signedPicardKernel_small_time
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B)
    (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) (hτ : t-s≤1) :
    |signedPicardKernel G H ((s,t),(x,y))-G ((s,t),(x,y))|≤
      B*gaussianTimeCorrectionBudget C*Real.sqrt (t-s)*gaussianHeatKernel (c*(t-s)) (x-y) := by
  have hsummable := signedParabolicPicard_summable G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht
  have he := hsummable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at he
  change G ((s,t),(x,y))+(∑' n,signedParabolicPicard G H (n+1) ((s,t),(x,y)))=
    ∑' n,signedParabolicPicard G H n ((s,t),(x,y)) at he
  have he' : signedPicardKernel G H ((s,t),(x,y))-G ((s,t),(x,y))=
      ∑' n,signedParabolicPicard G H (n+1) ((s,t),(x,y)) := by
    change (∑' n,signedParabolicPicard G H n ((s,t),(x,y)))-G ((s,t),(x,y))=_
    linarith [he]
  rw [he']
  have hn := norm_tsum_le_tsum_norm
    (signedParabolicPicard_tail_summable G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht).norm
  simpa only [Real.norm_eq_abs] using hn.trans
    (signedParabolicPicard_small_time G H hG hH T c B C hc hB hC hGb hHb s t x y hs hst ht hτ)

end
end LSV
