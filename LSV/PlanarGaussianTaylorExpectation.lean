import LSV.PlanarGaussianTaylorRemainder
import LSV.PlanarGaussianTaylorMoments
import LSV.PlanarGaussianRawMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

namespace PlanarGaussianStep

/-- The expectation of the genuine planar Taylor polynomial. The covariance
part is separated from the second-order correction of the nonzero mean. -/
theorem kernel_taylor_expectation (d : PlanarGaussianStep)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (z : ℝ × ℝ) :
    (∫y, φ y-φ z-fderiv ℝ φ z (y-z)-planarSecondDifferential φ z (y-z) (y-z)/2
      ∂d.kernel z) =
    (∫y,φ y ∂d.kernel z)-φ z-
      partialX φ z*(d.meanX z-z.1)-partialY φ z*(d.meanY z-z.2)-
      partialX (partialX φ) z*(d.lowerXX z)^2/2-
      partialY (partialX φ) z*(d.lowerXX z*d.lowerYX z)-
      partialY (partialY φ) z*((d.lowerYX z)^2+(d.lowerYY z)^2)/2-
      planarSecondDifferential φ z (d.meanX z-z.1,d.meanY z-z.2)
        (d.meanX z-z.1,d.meanY z-z.2)/2 := by
  have hiφ : Integrable φ (d.kernel z) := hφ.continuous.integrable_of_hasCompactSupport hc
  have hi := d.kernel_increment_integrable z
  have hq := d.kernel_increment_quadratic_integrable z
  have hp := hi.1.const_mul (partialX φ z)
  have hy := hi.2.const_mul (partialY φ z)
  have hxx := (hq.1.const_mul (partialX (partialX φ) z)).div_const 2
  have hxy := hq.2.1.const_mul (partialY (partialX φ) z)
  have hyy := (hq.2.2.const_mul (partialY (partialY φ) z)).div_const 2
  have h0 : Integrable (fun y => φ y-φ z) (d.kernel z) := hiφ.sub (integrable_const (φ z))
  have h1 : Integrable (fun y => φ y-φ z-partialX φ z*(y.1-z.1)) (d.kernel z) := h0.sub hp
  have h2 : Integrable (fun y => φ y-φ z-partialX φ z*(y.1-z.1)-partialY φ z*(y.2-z.2))
      (d.kernel z) := h1.sub hy
  have h3 : Integrable (fun y => φ y-φ z-partialX φ z*(y.1-z.1)-partialY φ z*(y.2-z.2)-
      partialX (partialX φ) z*(y.1-z.1)^2/2) (d.kernel z) := h2.sub hxx
  have h4 : Integrable (fun y => φ y-φ z-partialX φ z*(y.1-z.1)-partialY φ z*(y.2-z.2)-
      partialX (partialX φ) z*(y.1-z.1)^2/2-
      partialY (partialX φ) z*((y.1-z.1)*(y.2-z.2))) (d.kernel z) := h3.sub hxy
  have he (y : ℝ × ℝ) :
      φ y-φ z-fderiv ℝ φ z (y-z)-planarSecondDifferential φ z (y-z) (y-z)/2 =
      φ y-φ z-partialX φ z*(y.1-z.1)-partialY φ z*(y.2-z.2)-
      partialX (partialX φ) z*(y.1-z.1)^2/2-
      partialY (partialX φ) z*((y.1-z.1)*(y.2-z.2))-
      partialY (partialY φ) z*(y.2-z.2)^2/2 := by
    rw [planar_first_coordinates,planar_second_coordinates φ hφ]
    simp only [Prod.fst_sub,Prod.snd_sub]
    ring
  simp_rw [he]
  rw [integral_sub h4 hyy,integral_sub h3 hxy,integral_sub h2 hxx,
    integral_sub h1 hy,integral_sub h0 hp,integral_sub hiφ (integrable_const (φ z))]
  simp only [integral_const_mul,integral_div,integral_const,probReal_univ,one_smul]
  have hm := d.kernel_mean_increments z
  have hqv := d.kernel_raw_second_moments z
  rw [hm.1,hm.2,hqv.1,hqv.2.1,hqv.2.2,
    planar_second_coordinates φ hφ]
  simp only [Prod.fst,Prod.snd]
  ring

/-- A weak Taylor remainder for the actual Gaussian transition. The only
analytic budget imposed here belongs to the test function. -/
theorem kernel_taylor_remainder_bound (d : PlanarGaussianStep)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (B : ℝ) (hB : ∀z,‖iteratedFDeriv ℝ 3 φ z‖≤B) (z : ℝ × ℝ) :
    |∫y,φ y-φ z-fderiv ℝ φ z (y-z)-planarSecondDifferential φ z (y-z) (y-z)/2
      ∂d.kernel z| ≤ (B/2)*(∫y,‖y-z‖^3 ∂d.kernel z) := by
  have hi := (d.kernel_increment_norm_third_integrable z).const_mul (B/2)
  have hb (y : ℝ × ℝ) :
      ‖φ y-φ z-fderiv ℝ φ z (y-z)-planarSecondDifferential φ z (y-z) (y-z)/2‖ ≤
      (B/2)*‖y-z‖^3 := by
    simpa only [Real.norm_eq_abs,div_mul_eq_mul_div] using
      planar_second_taylor_remainder φ hφ B hB z y
  have hh := norm_integral_le_of_norm_le hi (ae_of_all _ hb)
  simpa only [Real.norm_eq_abs,integral_const_mul] using hh

end PlanarGaussianStep
end
end LSV
