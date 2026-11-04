import LSV.PlanarGaussianTaylorExpectation
import LSV.PlanarGenerator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- The true Hessian controls its value on a repeated displacement. -/
theorem planar_second_differential_bound (φ : ℝ × ℝ → ℝ) (B : ℝ)
    (hB : ∀z,‖iteratedFDeriv ℝ 2 φ z‖≤B) (z v : ℝ × ℝ) :
    |planarSecondDifferential φ z v v|≤B*‖v‖^2 := by
  have hh := (iteratedFDeriv ℝ 2 φ z).le_opNorm (fun _ => v)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    iteratedFDeriv_two_apply,Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hB z) (sq_nonneg _))

namespace PlanarCoefficientField

/-- Integrating the genuine generator with a frozen spatial state uses cell
integrals of the coefficients, not their values at cell endpoints. -/
theorem cell_integral_generator (d : PlanarCoefficientField)
    (φ : ℝ × ℝ → ℝ) (t h : ℝ) (z : ℝ × ℝ)
    (hd : ∀i,IntegrableOn (fun s => d.drift i (s,z)) (Ioc t (t+h)))
    (hc : ∀i,IntegrableOn (fun s => d.covariance i (s,z)) (Ioc t (t+h))) :
    planarCellIntegral (d.generator φ) t h z =
      partialX φ z*planarCellIntegral (d.drift 0) t h z+
      partialY φ z*planarCellIntegral (d.drift 1) t h z+
      partialX (partialX φ) z*planarCellIntegral (d.covariance 0) t h z/2+
      partialY (partialX φ) z*planarCellIntegral (d.covariance 1) t h z+
      partialY (partialY φ) z*planarCellIntegral (d.covariance 2) t h z/2 := by
  have h1 := (hd 0).mul_const (partialX φ z)
  have h2 := (hd 1).mul_const (partialY φ z)
  have h3 := ((hc 0).mul_const (partialX (partialX φ) z)).div_const 2
  have h4 := (hc 1).mul_const (partialY (partialX φ) z)
  have h5 := ((hc 2).mul_const (partialY (partialY φ) z)).div_const 2
  have ha12 : IntegrableOn (fun s => d.drift 0 (s,z)*partialX φ z+
      d.drift 1 (s,z)*partialY φ z) (Ioc t (t+h)) := h1.add h2
  have ha123 : IntegrableOn (fun s => d.drift 0 (s,z)*partialX φ z+
      d.drift 1 (s,z)*partialY φ z+d.covariance 0 (s,z)*partialX (partialX φ) z/2)
      (Ioc t (t+h)) := ha12.add h3
  have ha1234 : IntegrableOn (fun s => d.drift 0 (s,z)*partialX φ z+
      d.drift 1 (s,z)*partialY φ z+d.covariance 0 (s,z)*partialX (partialX φ) z/2+
      d.covariance 1 (s,z)*partialY (partialX φ) z) (Ioc t (t+h)) := ha123.add h4
  unfold planarCellIntegral
  simp_rw [d.generator_formula]
  rw [integral_add ha1234 h5,
    integral_add ha123 h4,
    integral_add ha12 h3,integral_add h1 h2]
  simp only [integral_div,integral_mul_const]
  ring

/-- Genuine one-step weak consistency for the planar Gaussian Euler kernel.
The coefficients may be merely Borel in time. The only derivatives in the
hypotheses are derivatives of the smooth compactly supported test. -/
theorem eulerStep_generator_defect (d : PlanarCoefficientField)
    (ε K T t h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h) (hT : h≤T)
    (hbd : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (B₂ B₃ : ℝ) (hB₂ : ∀z,‖iteratedFDeriv ℝ 2 φ z‖≤B₂)
    (hB₃ : ∀z,‖iteratedFDeriv ℝ 3 φ z‖≤B₃) (z : ℝ × ℝ) :
    |(∫y,φ y ∂(d.eulerStep t h).kernel z)-φ z-
      planarCellIntegral (d.generator φ) t h z| ≤
      h*(12*B₃*Real.exp (K*(Real.sqrt T+1/2))*Real.sqrt h+B₂*K^2*h/2) := by
  let b : ℝ × ℝ := (planarCellIntegral (d.drift 0) t h z,
    planarCellIntegral (d.drift 1) t h z)
  let R := ∫y,φ y-φ z-fderiv ℝ φ z (y-z)-
    planarSecondDifferential φ z (y-z) (y-z)/2 ∂(d.eulerStep t h).kernel z
  have hid (i : Fin 2) := planarCellIntegral_slice_integrable _
    (d.drift_measurable i) t h K (hbd.mono (fun s hs => hs i)) z
  have hic (i : Fin 3) := planarCellIntegral_slice_integrable _
    (d.covariance_measurable i) t h K (hbc.mono (fun s hs => hs i)) z
  have hf := d.eulerStep_factorization t h ε hh hε z hic (hell.mono (fun s hs => hs z))
  have he := (d.eulerStep t h).kernel_taylor_expectation φ hφ hcφ z
  rw [hf.1,hf.2.1,hf.2.2] at he
  have hg := d.cell_integral_generator φ t h z hid hic
  have hidt : (∫y,φ y ∂(d.eulerStep t h).kernel z)-φ z-
      planarCellIntegral (d.generator φ) t h z = R+planarSecondDifferential φ z b b/2 := by
    have hx : (d.eulerStep t h).meanX z-z.1=planarCellIntegral (d.drift 0) t h z := by
      simp only [eulerStep,add_sub_cancel_left]
    have hy : (d.eulerStep t h).meanY z-z.2=planarCellIntegral (d.drift 1) t h z := by
      simp only [eulerStep,add_sub_cancel_left]
    rw [hx,hy] at he
    dsimp only [R,b]
    rw [hg,he]
    ring
  have hB₂0 : 0≤B₂ := (norm_nonneg _).trans (hB₂ z)
  have hB₃0 : 0≤B₃ := (norm_nonneg _).trans (hB₃ z)
  have hR : |R|≤12*B₃*Real.exp (K*(Real.sqrt T+1/2))*h*Real.sqrt h := by
    have hb := (d.eulerStep t h).kernel_taylor_remainder_bound φ hφ B₃ hB₃ z
    have hm := d.eulerStep_norm_third_moment ε K T t h hε hK hh hT hbd hbc hell z
    have hh' := hb.trans (mul_le_mul_of_nonneg_left hm (by positivity : 0≤B₃/2))
    convert hh' using 1 <;> ring
  have hb : ‖b‖≤h*K := by
    change max |planarCellIntegral (d.drift 0) t h z|
      |planarCellIntegral (d.drift 1) t h z| ≤ h*K
    exact max_le (planarCellIntegral_norm_bound _ t h K hh.le
      (hbd.mono (fun s hs => hs 0)) z)
      (planarCellIntegral_norm_bound _ t h K hh.le (hbd.mono (fun s hs => hs 1)) z)
  have hH : |planarSecondDifferential φ z b b/2|≤B₂*K^2*h^2/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hb2 := pow_le_pow_left₀ (norm_nonneg b) hb 2
    have hhd := planar_second_differential_bound φ B₂ hB₂ z b
    calc _ ≤ B₂*‖b‖^2 := hhd
      _ ≤ B₂*(h*K)^2 := mul_le_mul_of_nonneg_left hb2 hB₂0
      _ = _ := by ring
  rw [hidt]
  exact (abs_add_le _ _).trans ((add_le_add hR hH).trans (by ring_nf; rfl))

end PlanarCoefficientField
end
end LSV
