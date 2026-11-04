import LSV.PeriodicGaussianInitialDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Unfold an integrable periodisation. Absolute summability of the integrals
follows from integrability on the line; it is not a separate hypothesis. -/
theorem integral_unit_periodisation (g : ℝ → ℝ) (hg : Integrable g) :
    (∫ x in (0:ℝ)..1, ∑' k : ℤ, g (x+(k:ℝ)))=∫ x, g x := by
  have hs := hg.hasSum_intervalIntegral_comp_add_int
  have hn := hg.norm.hasSum_intervalIntegral_comp_add_int
  have hsum : Summable (fun k : ℤ => ∫ x in Ioc (0:ℝ) 1, ‖g (x+(k:ℝ))‖) := by
    simpa only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)] using hn.summable
  have ht := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioc (0:ℝ) 1))
    (fun k : ℤ => (hg.comp_add_right (k:ℝ)).integrableOn) hsum
  rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num), ← ht]
  simpa only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)] using hs.tsum_eq

/-- Test-function identification of the periodic kernel with a Gaussian on
the line. Boundedness is deduced from continuity and periodicity. -/
theorem periodicGaussian_test_integral (L ε c : ℝ) (hL : 0 < L) (he : 0 < ε)
    (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f L) :
    (∫ x in Icc 0 L, f x*periodicGaussian L ε (x-c))=
      ∫ x, f x ∂gaussianReal c ⟨ε,he.le⟩ := by
  obtain ⟨C,_,hC⟩ := continuous_periodic_global_bound L L hL hL
    (fun z : ℝ × ℝ => f z.1) (hf.comp continuous_fst)
    ⟨fun _ => hp,fun _ _ => rfl⟩
  let v : ℝ≥0 := ⟨ε,he.le⟩
  let g := fun x : ℝ => f x*gaussianPDFReal c v x
  have hi : Integrable g := by
    simpa only [mul_comm] using (integrable_gaussianPDFReal c v).mul_bdd
      hf.aestronglyMeasurable (ae_of_all _ (fun x => hC (x,0)))
  have hiL : Integrable (fun x : ℝ => g (L*x)) := hi.comp_mul_left' hL.ne'
  have hsum (x : ℝ) : (∑' k : ℤ, g (L*(x+(k:ℝ))))=
      f (L*x)*periodicGaussian L ε (L*x-c) := by
    rw [periodicGaussian_eq_tsum_pdf L ε hL he, ← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp only [g]
    rw [show L*(x+(k:ℝ))=L*x+(k:ℝ)*L by ring, hp.int_mul k (L*x)]
    apply congrArg (fun r : ℝ => f (L*x)*r)
    rw [show L*x-c+(k:ℝ)*L=(L*x+(k:ℝ)*L)-c by ring]
    simpa only [zero_add] using
      (gaussianPDFReal_sub (μ := 0) (v := v) (L*x+(k:ℝ)*L) c).symm
  have hu := integral_unit_periodisation (fun x : ℝ => g (L*x)) hiL
  simp_rw [hsum] at hu
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (fun x : ℝ => f x*periodicGaussian L ε (x-c)) (a := 0) (b := 1) L
  simp only [smul_eq_mul,mul_zero,mul_one] at hscale
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
    ← hscale,hu,Measure.integral_comp_mul_left g L,abs_of_pos (inv_pos.mpr hL),smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]
  rw [integral_gaussianReal_eq_integral_smul (show v ≠ 0 by exact ne_of_gt he)]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => mul_comm _ _)

/-- The Gaussian in the preceding identity has precisely the variance ε;
this also fixes the convention for the independent standard Gaussian noises. -/
theorem standardGaussian_affine_map (ε c : ℝ) (he : 0 ≤ ε) :
    Measure.map (fun z : ℝ => c+Real.sqrt ε*z) (gaussianReal 0 1)=
      gaussianReal c ⟨ε,he⟩ := by
  rw [show (fun z : ℝ => c+Real.sqrt ε*z)=(fun z : ℝ => c+z) ∘
      (fun z : ℝ => Real.sqrt ε*z) by rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul]
  simp only [mul_zero,mul_one,gaussianReal_map_const_add,zero_add]
  congr 1
  exact NNReal.coe_injective (Real.sq_sqrt he)

/-- Exact test identity against a standard Gaussian, with no smoothness
assumption on the test beyond continuity on the circle. -/
theorem periodicGaussian_test_standard (L ε c : ℝ) (hL : 0 < L) (he : 0 < ε)
    (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f L) :
    (∫ x in Icc 0 L, f x*periodicGaussian L ε (x-c))=
      ∫ z, f (c+Real.sqrt ε*z) ∂gaussianReal 0 1 := by
  rw [periodicGaussian_test_integral L ε c hL he f hf hp,
    ← standardGaussian_affine_map ε c he.le,
    integral_map_of_stronglyMeasurable (by fun_prop) hf.stronglyMeasurable]

end
end LSV
