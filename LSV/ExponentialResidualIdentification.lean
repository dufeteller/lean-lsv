import LSV.PeriodicWeakPairing

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
namespace PeriodicLSVCoefficients

/-- Equality with the calibrated flux appearing in the entropy data,
not merely with a separately defined normalised exponential expression. -/
theorem densityData_calibrated_flux (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (z : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hz : ContDiff ℝ ∞ z) (hzper : PeriodicXY z d.Lx d.Ly) (w : ℝ × ℝ) :
    (d.densityData q z hq hpq hpqper hz hzper).w w*
      (d.densityData q z hq hpq hpqper hz hzper).p w =
      expDensity d.Ly q (tiltedEntropyPotential d.V z) w := by
  have hf := expDensity_calibrated_flux d.Ly d.hLy q d.V z hpq d.sV.continuous d.pV hz.continuous w
  let e := d.densityData q z hq hpq hpqper hz hzper
  change (d.V w/e.M w.1)*expDensity d.Ly q z w = _
  have hm : e.M w.1 =
      ((∫ y in Icc 0 d.Ly, d.V (w.1,y)*expDensity d.Ly q z (w.1,y))/q w.1) := by
    change e.r w.1/e.q w.1 = _
    rw [d.densityData_marginal q z hq hpq hpqper hz hzper]
    rfl
  rw [hm]
  convert hf using 1 <;> ring

/-- The square-root mixed flux is the mixed flux of the same constructed
TorusLSVData, with no additional covariance identity supplied. -/
theorem densityData_mixed_flux (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (z : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hz : ContDiff ℝ ∞ z) (hzper : PeriodicXY z d.Lx d.Ly) (w : ℝ × ℝ) :
    (d.densityData q z hq hpq hpqper hz hzper).C0 w =
      d.rho w*d.eta w.2*Real.sqrt (d.a w.1)*
        (Real.sqrt (expDensity d.Ly q (tiltedEntropyPotential d.V z) w)*
          Real.sqrt (expDensity d.Ly q z w)) := by
  let e := d.densityData q z hq hpq hpqper hz hzper
  have hf := d.densityData_calibrated_flux q z hq hpq hpqper hz hzper w
  have hs : Real.sqrt (expDensity d.Ly q (tiltedEntropyPotential d.V z) w)*
      Real.sqrt (expDensity d.Ly q z w) = Real.sqrt (e.w w)*e.p w := by
    rw [← hf]
    change Real.sqrt (e.w w*e.p w)*Real.sqrt (e.p w)=_
    rw [Real.sqrt_mul (e.w_pos w).le]
    calc
      Real.sqrt (e.w w)*Real.sqrt (e.p w)*Real.sqrt (e.p w) =
          Real.sqrt (e.w w)*(Real.sqrt (e.p w))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (e.pp w).le]
  rw [hs]
  change e.rho w*e.eta w.2*Real.sqrt (e.a w.1*e.w w)*e.p w = _
  rw [Real.sqrt_mul (e.pa w.1).le]
  change d.rho w*d.eta w.2*(Real.sqrt (d.a w.1)*Real.sqrt (e.w w))*e.p w = _
  ring

/-- The continuous finite residual's weak operator is now connected to
the ACTUAL second-order differential operator used by the entropy proof. -/
theorem exponentialWeakPairing_eq_operator (d : PeriodicLSVCoefficients)
    (q : ℝ → ℝ) (z φ : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hz : ContDiff ℝ ∞ z) (hzper : PeriodicXY z d.Lx d.Ly)
    (hφ : ContDiff ℝ ∞ φ) (hpφ : PeriodicXY φ d.Lx d.Ly) :
    d.exponentialWeakPairing q z φ = rectIntegral d.Lx d.Ly
      (fun x y => φ (x,y)*(d.densityData q z hq hpq hpqper hz hzper).operator (x,y)) := by
  let e := d.densityData q z hq hpq hpqper hz hzper
  change d.exponentialWeakPairing q z φ = rectIntegral e.Lx e.Ly (fun x y => φ (x,y)*e.operator (x,y))
  rw [e.operator_test_pairing φ hφ hpφ]
  unfold exponentialWeakPairing
  congr 1
  funext x y
  rw [d.densityData_mixed_flux q z hq hpq hpqper hz hzper]
  have hP : e.P (x,y) = d.a x*expDensity d.Ly q (tiltedEntropyPotential d.V z) (x,y) := by
    change (d.a x*e.w (x,y))*e.p (x,y)=_
    rw [mul_assoc,d.densityData_calibrated_flux q z hq hpq hpqper hz hzper]
  change _ = (partialX (partialX φ) (x,y)-partialX φ (x,y))/2*e.P (x,y)+
    partialY (partialX φ) (x,y)*(d.rho (x,y)*d.eta y*Real.sqrt (d.a x)*
      (Real.sqrt (expDensity d.Ly q (tiltedEntropyPotential d.V z) (x,y))*
       Real.sqrt (expDensity d.Ly q z (x,y))))+
    partialY (partialY φ) (x,y)/2*((d.eta y)^2*expDensity d.Ly q z (x,y))+
    partialY φ (x,y)*(d.b y*expDensity d.Ly q z (x,y))
  rw [hP]
  dsimp [priceTestKernel,factorTestKernel,mixedTestKernel]
  ring
end PeriodicLSVCoefficients
end
end LSV
