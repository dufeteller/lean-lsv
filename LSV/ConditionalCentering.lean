import LSV.TorusScores

open MeasureTheory Set

namespace LSV

/-- A normalized weighted score has mean zero. All integrals are real. -/
theorem weighted_mean_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T F : Ω → ℝ) (Q : ℝ) (hQ : Q ≠ 0)
    (hT : Integrable T μ) (hTF : Integrable (fun y => T y*F y) μ)
    (hmass : (∫ y, T y ∂μ) = Q) :
    (∫ y, T y*(F y-(∫ z, T z*F z ∂μ)/Q) ∂μ) = 0 := by
  let m := (∫ z, T z*F z ∂μ)/Q
  have he : (fun y => T y*(F y-m)) = (fun y => T y*F y-m*T y) := by funext y; ring
  change (∫ y, T y*(F y-m) ∂μ) = 0
  rw [he,integral_sub hTF (hT.const_mul m),integral_const_mul,hmass]
  dsimp [m]
  field_simp
  <;> ring

/-- The price covariance cancellation with means defined by their actual
integrals, on a compact factor period. Q is the calibrated mass of T. -/
theorem conditional_price_centering
    (T F L : ℝ → ℝ) (ell Q a c : ℝ) (hQ : Q ≠ 0)
    (hT : Continuous T) (hF : Continuous F) (hL : Continuous L)
    (hmass : (∫ y in Icc 0 ell, T y) = Q) :
    let m := (∫ y in Icc 0 ell, T y*F y)/Q
    let n := (∫ y in Icc 0 ell, T y*L y)/Q
    (∫ y in Icc 0 ell, F y*(c*T y+a*T y*(F y+L y-m-n))) =
      (∫ y in Icc 0 ell, a*T y*(F y-m)^2+a*T y*(F y-m)*(L y-n)) + c*Q*m := by
  intro m n
  have hTF : Integrable (fun y => T y*F y) (volume.restrict (Icc 0 ell)) :=
    (hT.mul hF).integrableOn_Icc
  have hzF := weighted_mean_zero T F Q hQ hT.integrableOn_Icc hTF hmass
  have hzL := weighted_mean_zero T L Q hQ hT.integrableOn_Icc
    (hT.mul hL).integrableOn_Icc hmass
  change (∫ y in Icc 0 ell, T y*(F y-m)) = 0 at hzF
  change (∫ y in Icc 0 ell, T y*(L y-n)) = 0 at hzL
  have hcov : (∫ y in Icc 0 ell, T y*(F y*(F y+L y-m-n))) =
      (∫ y in Icc 0 ell, T y*(F y-m)^2+T y*(F y-m)*(L y-n)) := by
    have he : (fun y => T y*(F y*(F y+L y-m-n))) =
        (fun y => (T y*(F y-m)^2+T y*(F y-m)*(L y-n))+
          (m*(T y*(F y-m))+m*(T y*(L y-n)))) := by funext y; ring
    have h1 : Integrable (fun y => T y*(F y-m)^2+T y*(F y-m)*(L y-n))
        (volume.restrict (Icc 0 ell)) := by apply Continuous.integrableOn_Icc; fun_prop
    have h2 : Integrable (fun y => m*(T y*(F y-m)))
        (volume.restrict (Icc 0 ell)) := by apply Continuous.integrableOn_Icc; fun_prop
    have h3 : Integrable (fun y => m*(T y*(L y-n)))
        (volume.restrict (Icc 0 ell)) := by apply Continuous.integrableOn_Icc; fun_prop
    have h23 : Integrable (fun y => m*(T y*(F y-m))+m*(T y*(L y-n)))
        (volume.restrict (Icc 0 ell)) := h2.add h3
    rw [he,integral_add h1 h23,integral_add h2 h3,
      integral_const_mul,integral_const_mul,hzF,hzL]
    ring
  have he : (fun y => F y*(c*T y+a*T y*(F y+L y-m-n))) =
      (fun y => c*(T y*F y)+a*(T y*(F y*(F y+L y-m-n)))) := by funext y; ring
  have hi1 : Integrable (fun y => c*(T y*F y)) (volume.restrict (Icc 0 ell)) :=
    hTF.const_mul c
  have hi2 : Integrable (fun y => a*(T y*(F y*(F y+L y-m-n))))
      (volume.restrict (Icc 0 ell)) := by apply Continuous.integrableOn_Icc; fun_prop
  rw [he,integral_add hi1 hi2,integral_const_mul,integral_const_mul,hcov]
  have he2 : (fun y => a*T y*(F y-m)^2+a*T y*(F y-m)*(L y-n)) =
      (fun y => a*(T y*(F y-m)^2+T y*(F y-m)*(L y-n))) := by funext y; ring
  rw [he2,integral_const_mul]
  have hm : Q*m = ∫ y in Icc 0 ell, T y*F y := by dsimp [m]; field_simp
  rw [← hm]
  ring

end LSV
