import LSV.GaussianVolterraSeriesIdentificationAE
import LSV.GaussianSignedPicardGlobalBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

theorem gaussianHeatKernel_le_center (t z : ℝ) (ht : 0<t) :
    gaussianHeatKernel t z≤gaussianHeatKernel t 0 := by
  unfold gaussianHeatKernel
  simp only [zero_pow (by omega : 2≠0),neg_zero,zero_div,Real.exp_zero,mul_one]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (by positivity)))

/-- The L1 budget of the actual convolution product follows by applying
the signed estimate to the absolute values. -/
theorem signedParabolicConvolution_integral_abs_bound
    (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c α β B C : ℝ) (hc : 0<c) (hα : 0<α) (hβ : 0<β) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c α B) (hHb : HasGaussianKernelBound H T c β C)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    (∫ z : ℝ × ℝ,‖G ((s,z.1),(x,z.2))*H ((z.1,t),(z.2,y))‖
      ∂((volume.restrict (Ioc s t)).prod volume))≤B*C*gaussianSpaceTimeKernel c (α+β) (t-s) (x-y) := by
  have hGb' : HasGaussianKernelBound (fun w=>|G w|) T c α B := by
    intro u v hu huv hv z w
    simpa only [abs_abs] using hGb u v hu huv hv z w
  have hHb' : HasGaussianKernelBound (fun w=>|H w|) T c β C := by
    intro u v hu huv hv z w
    simpa only [abs_abs] using hHb u v hu huv hv z w
  have hGa : Measurable (fun w=>|G w|) := by simpa only [Real.norm_eq_abs] using hG.norm
  have hHa : Measurable (fun w=>|H w|) := by simpa only [Real.norm_eq_abs] using hH.norm
  have hh := signedParabolicConvolution_bound (fun w=>|G w|) (fun w=>|H w|) hGa hHa
    T c α β B C hc hα hβ hB hC hGb' hHb' s t x y hs hst ht
  have hpos : 0≤signedParabolicConvolution (fun w=>|G w|) (fun w=>|H w|) ((s,t),(x,y)) := by
    apply intervalIntegral.integral_nonneg hst.le
    intro u hu
    exact integral_nonneg (fun z=>mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [abs_of_nonneg hpos] at hh
  simpa only [signedParabolicConvolution,intervalIntegral.integral_of_le hst.le,
    ← integral_prod _ hh.1,Real.norm_eq_abs,abs_mul] using hh.2

/-- Fubini for one true convolution and an arbitrary probability initial
law. Its product integrability is derived from the Gaussian envelope. -/
theorem signedParabolicConvolution_initial_average
    (μ : ProbabilityMeasure ℝ) (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c α β B C : ℝ) (hc : 0<c) (hα : 0<α) (hβ : 0<β) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c α B) (hHb : HasGaussianKernelBound H T c β C)
    (s t y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    (∫ x,signedParabolicConvolution G H ((s,t),(x,y)) ∂(μ:Measure ℝ))=
      ∫ u in s..t,∫ z,(∫ x,G ((s,u),(x,z)) ∂(μ:Measure ℝ))*H ((u,t),(z,y)) := by
  let F := fun w : ℝ × (ℝ × ℝ)=>G ((s,w.2.1),(w.1,w.2.2))*H ((w.2.1,t),(w.2.2,y))
  let m : Measure (ℝ × ℝ) := (volume.restrict (Ioc s t)).prod volume
  have hFm : Measurable F := (hG.comp (by fun_prop)).mul (hH.comp (by fun_prop))
  have hI (x : ℝ) : Integrable (fun z : ℝ × ℝ=>F (x,z)) m :=
    (signedParabolicConvolution_bound G H hG hH T c α β B C hc hα hβ hB hC hGb hHb s t x y hs hst ht).1
  have hFb (x : ℝ) : (∫ z : ℝ × ℝ,‖F (x,z)‖ ∂m)≤
      B*C*gaussianTimeKernel (α+β) (t-s)*gaussianHeatKernel (c*(t-s)) 0 := by
    have hh := signedParabolicConvolution_integral_abs_bound G H hG hH T c α β B C hc hα hβ hB hC hGb hHb s t x y hs hst ht
    apply hh.trans
    simpa only [gaussianSpaceTimeKernel,mul_assoc] using mul_le_mul_of_nonneg_left
      (gaussianHeatKernel_le_center _ (x-y) (mul_pos hc (sub_pos.mpr hst)))
      (mul_nonneg (mul_nonneg hB hC) (gaussianTimeKernel_pos (α+β) (t-s) (add_pos hα hβ) (sub_pos.mpr hst)).le)
  have hFI : Integrable F ((μ:Measure ℝ).prod m) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hI,?_⟩
    apply (integrable_const (B*C*gaussianTimeKernel (α+β) (t-s)*gaussianHeatKernel (c*(t-s)) 0)).mono'
      hFm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (integral_nonneg (fun z=>norm_nonneg _))]; exact hFb x)
  have hleft (x : ℝ) : signedParabolicConvolution G H ((s,t),(x,y))=∫ z,F (x,z) ∂m := by
    rw [signedParabolicConvolution,intervalIntegral.integral_of_le hst.le]
    exact (integral_prod _ (hI x)).symm
  simp_rw [hleft]
  rw [integral_integral_swap hFI]
  rw [integral_prod _ hFI.integral_prod_right,← intervalIntegral.integral_of_le hst.le]
  simp_rw [F,integral_mul_const]

/-- Source-law averaging commutes with every finite Duhamel iteration. -/
theorem signedVolterraIterate_initial_average
    (μ : ProbabilityMeasure ℝ) (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B) (hHb : HasGaussianKernelBound H T c (1/2) C)
    (n : ℕ) : ∀t∈Ioc 0 T,∀y,
      signedVolterraIterate (fun w : ℝ × ℝ=>∫x,G ((0,w.1),(x,w.2)) ∂(μ:Measure ℝ)) H n (t,y)=
        ∫x,signedParabolicPicard G H n ((0,t),(x,y)) ∂(μ:Measure ℝ) := by
  induction n with
  | zero => intro t ht y; rfl
  | succ n hn =>
    intro t ht y
    have he := signedParabolicConvolution_initial_average μ (signedParabolicPicard G H n) H
      (signedParabolicPicard_measurable G H hG hH n) hH T c ((n:ℝ)/2+1) (1/2) (B*C^n) C
      hc (by positivity) (by norm_num) (mul_nonneg hB (pow_nonneg hC _)) hC
      (signedParabolicPicard_bound G H hG hH T c B C hc hB hC hGb hHb n) hHb 0 t y le_rfl ht.1 ht.2
    change signedVolterraAction (signedVolterraIterate _ H n) H (t,y)=_
    rw [show signedParabolicPicard G H (n+1)=signedParabolicConvolution (signedParabolicPicard G H n) H by rfl,he]
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [uIoo_of_le ht.1.le] at hu
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by dsimp only; rw [hn u ⟨hu.1,hu.2.le.trans ht.2⟩ z])

/-- Averaging and the actual infinite signed series commute. The series
of integral norms is proved summable, uniformly over the initial law. -/
theorem signedPicardKernel_integral_series
    (μ : ProbabilityMeasure ℝ) (G H : SignedParabolicKernel) (hG : Measurable G) (hH : Measurable H)
    (T c B C : ℝ) (hc : 0<c) (hB : 0≤B) (hC : 0≤C)
    (hGb : HasGaussianKernelBound G T c 1 B) (hHb : HasGaussianKernelBound H T c (1/2) C)
    (s t y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    (∫ x,signedPicardKernel G H ((s,t),(x,y)) ∂(μ:Measure ℝ))=
      ∑'n,∫x,signedParabolicPicard G H n ((s,t),(x,y)) ∂(μ:Measure ℝ) := by
  let b := fun n : ℕ=>B*C^n*gaussianTimeKernel ((n:ℝ)/2+1) (t-s)*gaussianHeatKernel (c*(t-s)) 0
  have hbs : Summable b := by
    apply (summable_nat_add_iff 1).mp
    have hh := ((gaussianTime_correction_series_summable C (t-s) (sub_pos.mpr hst)).mul_left B).mul_right
      (gaussianHeatKernel (c*(t-s)) 0)
    simpa only [b,Nat.cast_add,Nat.cast_one,mul_assoc] using hh
  have hbound (n : ℕ) (x : ℝ) : ‖signedParabolicPicard G H n ((s,t),(x,y))‖≤b n := by
    have hh := signedParabolicPicard_bound G H hG hH T c B C hc hB hC hGb hHb n s t hs hst ht x y
    rw [Real.norm_eq_abs]
    apply hh.trans
    simpa only [gaussianSpaceTimeKernel,b,mul_assoc] using mul_le_mul_of_nonneg_left
      (gaussianHeatKernel_le_center _ (x-y) (mul_pos hc (sub_pos.mpr hst)))
      (mul_nonneg (mul_nonneg hB (pow_nonneg hC n))
        (gaussianTimeKernel_pos ((n:ℝ)/2+1) (t-s) (by positivity) (sub_pos.mpr hst)).le)
  have hI (n : ℕ) : Integrable (fun x=>signedParabolicPicard G H n ((s,t),(x,y))) (μ:Measure ℝ) :=
    (integrable_const (b n)).mono'
      ((signedParabolicPicard_measurable G H hG hH n).comp
        ((measurable_const.prodMk measurable_const).prodMk (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (ae_of_all _ (hbound n))
  have hsum : Summable (fun n=>∫x,‖signedParabolicPicard G H n ((s,t),(x,y))‖ ∂(μ:Measure ℝ)) := by
    apply hbs.of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg (fun x=>norm_nonneg _))]
    have hh := integral_mono_ae (hI n).norm (integrable_const (b n)) (ae_of_all _ (hbound n))
    simpa using hh
  exact (integral_tsum_of_summable_integral_norm hI hsum).symm

end
end LSV
