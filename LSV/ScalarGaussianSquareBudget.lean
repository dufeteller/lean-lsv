import LSV.ScalarSmoothedEquation
import LSV.IntegralKernelSquare

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The second kernel marginal also has mass one. Reflection does not
introduce a boundary term on the circle. -/
theorem periodicGaussian_reflected_mass (L ε x : ℝ) (hL : 0<L) (he : 0<ε) :
    (∫ y in Icc 0 L, periodicGaussian L ε (x-y))=1 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_comp_sub_left]
  have hp := (periodicGaussian_periodic L ε hL).intervalIntegral_add_eq (x-L) 0
  have hr : (x-L)+L=x := by ring
  simpa only [hr,sub_zero,zero_add] using hp.trans
    (by simpa using periodicGaussian_mass L ε hL he)

/-- Spatial Gaussian smoothing is an L2 contraction, including for merely
integrable input densities with a finite square integral. -/
theorem periodicGaussian_convolution_square (L ε : ℝ) (hL : 0<L) (he : 0<ε)
    (f : ℝ → ℝ) (hf : Integrable f (volume.restrict (Icc 0 L)))
    (hs : Integrable (fun y => (f y)^2) (volume.restrict (Icc 0 L))) :
    Integrable (fun x => (∫ y in Icc 0 L, periodicGaussian L ε (x-y)*f y)^2)
      (volume.restrict (Icc 0 L)) ∧
      (∫ x in Icc 0 L, (∫ y in Icc 0 L, periodicGaussian L ε (x-y)*f y)^2)≤
        ∫ y in Icc 0 L, (f y)^2 := by
  let K := ScalarPeriodicKernel.gaussian L ε hL he
  obtain ⟨B,_,hB⟩ := K.bounded hL
  have hrow (x : ℝ) : (∫ y in Icc 0 L, |periodicGaussian L ε (x-y)|)≤1 := by
    simp_rw [abs_of_pos (periodicGaussian_positive L ε hL he _)]
    exact (periodicGaussian_reflected_mass L ε x hL he).le
  have hcol (y : ℝ) : (∫ x in Icc 0 L, |periodicGaussian L ε (x-y)|)≤1 := by
    simp_rw [abs_of_pos (periodicGaussian_positive L ε hL he _)]
    exact (periodicGaussian_shift_mass L ε y hL he).le
  have hb := bounded_kernel_square_estimate (volume.restrict (Icc 0 L))
    (volume.restrict (Icc 0 L)) (fun w => periodicGaussian L ε (w.1-w.2))
    (K.smooth.continuous.comp (continuous_fst.sub continuous_snd)) B 1
    (fun w => hB (w.1-w.2)) zero_le_one hrow hcol f hf hs
  simpa only [one_pow,one_mul] using hb

namespace SmoothPeriodicScalarInput

/-- The initial square energy of the actual smoothed scalar law is bounded
by the primitive initial density, uniformly in the smoothing parameter. -/
theorem gaussian_smoothed_initial_square (d : SmoothPeriodicScalarInput)
    (ε : ℝ) (he : 0<ε) :
    (∫ x in Icc 0 d.L,
      (d.smoothedDensity (ScalarPeriodicKernel.gaussian d.L ε d.hL he) 0 x)^2)≤
        ∫ y in Icc 0 d.L, (d.r y)^2 := by
  let K := ScalarPeriodicKernel.gaussian d.L ε d.hL he
  have heq (x : ℝ) : d.smoothedDensity K 0 x=
      ∫ y in Icc 0 d.L, periodicGaussian d.L ε (x-y)*d.r y := by
    have hh := d.weakLaw_initial (K.circleTest x)
    simp_rw [K.circleTest_coe d.hL] at hh
    change d.smoothedDensity K 0 x=_ at hh
    rw [hh]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => mul_comm _ _)
  change (∫ x in Icc 0 d.L, (d.smoothedDensity K 0 x)^2)≤_
  simp_rw [heq]
  exact (periodicGaussian_convolution_square d.L ε d.hL he d.r
    d.smooth_r.continuous.integrableOn_Icc (d.smooth_r.continuous.pow 2).integrableOn_Icc).2

end SmoothPeriodicScalarInput
end
end LSV
