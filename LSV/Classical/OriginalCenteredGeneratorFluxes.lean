import LSV.Classical.CenteredWeakEquation

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Zero extension commutes with the mixed square-root product, without
any assertion about derivatives across the boundary. -/
theorem centeredSpaceTimeField_sqrt_product (Lx Ly : ℝ) (F p : ℝ×(ℝ×ℝ)→ℝ)
    (w : ℝ×(ℝ×ℝ)) :
    centeredSpaceTimeField Lx Ly (fun u=>Real.sqrt (F u)*Real.sqrt (p u)) w=
      Real.sqrt (centeredSpaceTimeField Lx Ly F w)*Real.sqrt (centeredSpaceTimeField Lx Ly p w) := by
  dsimp only [centeredSpaceTimeField]
  by_cases hw : w.2+(Lx/2,Ly/2)∈Icc 0 Lx ×ˢ Icc 0 Ly
  · simp only [indicator_of_mem hw]
  · simp only [indicator_of_notMem hw,Real.sqrt_zero,mul_zero]

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem centeredActualFluxes_factor (L : S.StrongDensityLimit) (w : ℝ×(ℝ×ℝ)) :
    S.centeredActualFluxes L 2 w=
      (g.timeEta (w.1,w.2.2+g.initial.Ly/2))^2*S.centeredDensity L w ∧
    S.centeredActualFluxes L 3 w=
      g.timeDrift (w.1,w.2.2+g.initial.Ly/2)*S.centeredDensity L w := by
  constructor
  · exact centeredSpaceTimeField_mul _ _ (fun u=>(g.timeEta (u.1,u.2.2))^2) L.density w
  · exact centeredSpaceTimeField_mul _ _ (fun u=>g.timeDrift (u.1,u.2.2)) L.density w

/-- True price and mixed flux identities expressed through the physical
conditional quotient. All multipliers are retained explicitly. -/
theorem centeredActualFluxes_price_mixed (L : S.StrongDensityLimit) :
    ∀ᵐ w ∂(compactTimeMeasure g.T).prod (volume : Measure (ℝ×ℝ)),
      let F:=wholeSpaceCalibratedFlux (S.centeredDensity L)
        (fun u=>g.timeV (u.1,u.2+(g.initial.Lx/2,g.initial.Ly/2)))
      S.centeredActualFluxes L 0 w=g.a (w.1,w.2.1+g.initial.Lx/2)*F w ∧
      S.centeredActualFluxes L 1 w=
        g.timeRho (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2))*
        g.timeEta (w.1,w.2.2+g.initial.Ly/2)*
        Real.sqrt (g.a (w.1,w.2.1+g.initial.Lx/2))*
        (Real.sqrt (F w)*Real.sqrt (S.centeredDensity L w)) := by
  filter_upwards [S.centered_actual_calibratedFlux L] with w hw
  dsimp only
  constructor
  · change centeredSpaceTimeField g.initial.Lx g.initial.Ly
      (fun u=>g.a (u.1,u.2.1)*g.limitCalibratedFlux L.density ((u.1,u.2.1),u.2.2)) w=_
    rw [centeredSpaceTimeField_mul,hw]
    rfl
  · change centeredSpaceTimeField g.initial.Lx g.initial.Ly
      (fun u=>g.timeCorrelationEta u*(Real.sqrt (g.a (u.1,u.2.1))*
        (Real.sqrt (g.limitCalibratedFlux L.density ((u.1,u.2.1),u.2.2))*Real.sqrt (L.density u)))) w=_
    rw [centeredSpaceTimeField_mul,centeredSpaceTimeField_mul,
      centeredSpaceTimeField_sqrt_product,hw]
    dsimp only [ClassicalPeriodicScalarCurve.timeCorrelationEta]
    change (g.timeRho (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2))*
      g.timeEta (w.1,w.2.2+g.initial.Ly/2))*(Real.sqrt (g.a (w.1,w.2.1+g.initial.Lx/2))*
      (Real.sqrt _*Real.sqrt (S.centeredDensity L w)))=_
    ring

end ClassicalSelectedFiniteDensitySequence
namespace OriginalLSVCoefficientValues

/-- Exact translation of all coefficient values used in the original
nonlinear approximation; no time regularity or new derivatives are needed. -/
theorem original_centered_coefficients (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (n : ℕ) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (w : ℝ×(ℝ×ℝ)) :
    let g:=d.classicalScalarCurve hT n lam hlam μ₀
    g.a (w.1,w.2.1+g.initial.Lx/2)=originalLocalVarianceApproximation d.T d.amin n d.a (w.1,w.2.1) ∧
    g.timeEta (w.1,w.2.2+g.initial.Ly/2)=originalDiffusionApproximation d.T d.etaMax n d.eta (w.1,w.2.2) ∧
    g.timeDrift (w.1,w.2.2+g.initial.Ly/2)=originalDriftApproximation d.T n d.b (w.1,w.2.2) ∧
    g.timeRho (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2))=originalCorrelationApproximation d.T n d.rho w := by
  have he : (2*driftTorusRadius n)/2=driftTorusRadius n := by ring
  dsimp only
  constructor
  · change originalLocalVarianceApproximation d.T d.amin n d.a
      (w.1,w.2.1+(2*driftTorusRadius n)/2-driftTorusRadius n)=_
    rw [he,add_sub_cancel_right]
  constructor
  · change originalDiffusionApproximation d.T d.etaMax n d.eta
      (w.1,w.2.2+(2*driftTorusRadius n)/2-(2*driftTorusRadius n)/2)=_
    rw [add_sub_cancel_right]
  constructor
  · change originalDriftApproximation d.T n d.b
      (w.1,w.2.2+(2*driftTorusRadius n)/2-(2*driftTorusRadius n)/2)=_
    rw [add_sub_cancel_right]
  · change originalCorrelationApproximation d.T n d.rho
      (w.1,(w.2.1+(2*driftTorusRadius n)/2-(2*driftTorusRadius n)/2,
        w.2.2+(2*driftTorusRadius n)/2-(2*driftTorusRadius n)/2))=_
    simp only [add_sub_cancel_right]

/-- All four actual fluxes are identified on the same physical space,
with the same density and the concrete approximating coefficients. -/
theorem periodicEntropyFamily_centered_generatorFluxes (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) :
    let F:=d.periodicEntropyFamily hT lam hlam μ₀
    let pn:=d.periodicEntropyFamilyDensity hT lam hlam μ₀ n
    let fn:=wholeSpaceCalibratedFlux pn (originalVarianceApproximation d.T n d.ell)
    ∀ᵐ w ∂(compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)),
      (F.systems n).centeredActualFluxes (F.limit n) 0 w=
        originalLocalVarianceApproximation d.T d.amin n d.a (w.1,w.2.1)*fn w ∧
      (F.systems n).centeredActualFluxes (F.limit n) 1 w=
        originalCorrelationApproximation d.T n d.rho w*
        originalDiffusionApproximation d.T d.etaMax n d.eta (w.1,w.2.2)*
        Real.sqrt (originalLocalVarianceApproximation d.T d.amin n d.a (w.1,w.2.1))*
        (Real.sqrt (fn w)*Real.sqrt (pn w)) ∧
      (F.systems n).centeredActualFluxes (F.limit n) 2 w=
        (originalDiffusionApproximation d.T d.etaMax n d.eta (w.1,w.2.2))^2*pn w ∧
      (F.systems n).centeredActualFluxes (F.limit n) 3 w=
        originalDriftApproximation d.T n d.b (w.1,w.2.2)*pn w := by
  intro F pn fn
  let g:=d.classicalScalarCurve hT n lam hlam μ₀
  have he : (fun w=>g.timeV (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2)))=
      originalVarianceApproximation d.T n d.ell :=
    funext (fun w=>d.original_centered_timeVariance hT n lam hlam μ₀ w)
  have hp:=(F.systems n).centeredActualFluxes_price_mixed (F.limit n)
  rw [he] at hp
  filter_upwards [hp] with w hw
  obtain ⟨ha,hη,hb,hρ⟩:=d.original_centered_coefficients hT n lam hlam μ₀ w
  obtain ⟨hD,hb'⟩:=(F.systems n).centeredActualFluxes_factor (F.limit n) w
  rw [ha] at hw
  rw [hη,hρ] at hw
  rw [hη] at hD
  rw [hb] at hb'
  exact ⟨hw.1,hw.2,hD,hb'⟩

end OriginalLSVCoefficientValues
end
end LSV
