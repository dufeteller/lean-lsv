import LSV.Classical.CenteredFluxAlgebra
import LSV.Classical.OriginalCenteredCoefficientMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The prescribed marginal of the actual weak limit is its actual factor
integral. Thus its calibrated flux can be recomputed from that same density,
including on the zero-marginal set. -/
theorem actual_calibratedFlux_eq_fibre_quotient (L : S.StrongDensityLimit) :
    (fun w : ℝ×(ℝ×ℝ)=>g.limitCalibratedFlux L.density ((w.1,w.2.1),w.2.2))
      =ᵐ[S.occupationBase]
    (fun w=>g.timeV w*L.density w /
      ((∫ y in Icc 0 g.initial.Ly,g.timeV (w.1,(w.2.1,y))*L.density (w.1,(w.2.1,y)))/
       (∫ y in Icc 0 g.initial.Ly,L.density (w.1,(w.2.1,y))))) := by
  have hpm:=S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have hpm' : ∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      (∫ y in Icc 0 g.initial.Ly,L.density (w.1.1,(w.1.2,y)))=g.q w.1 :=
    Measure.quasiMeasurePreserving_fst.ae hpm
  have hm:=measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have hh:=(MeasurePreserving.symm MeasurableEquiv.prodAssoc hm).quasiMeasurePreserving.ae hpm'
  have he : activeTimeMeasure g.T=compactTimeMeasure g.T:=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=(volume : Measure ℝ)))
  change ∀ᵐ w ∂(activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly),
    (∫ y in Icc 0 g.initial.Ly,L.density (w.1,(w.2.1,y)))=g.q (w.1,w.2.1) at hh
  rw [he] at hh
  filter_upwards [hh] with w hw
  change g.timeV w*L.density w / ((∫ y in Icc 0 g.initial.Ly,
    g.timeV (w.1,(w.2.1,y))*L.density (w.1,(w.2.1,y)))/g.q (w.1,w.2.1))=_
  rw [hw]

/-- Exact nonlinear flux identity after centring. This is the real periodic
flux from the weak equation, not a new candidate with only the same mass. -/
theorem centered_actual_calibratedFlux (L : S.StrongDensityLimit) :
    centeredSpaceTimeField g.initial.Lx g.initial.Ly
      (fun w=>g.limitCalibratedFlux L.density ((w.1,w.2.1),w.2.2))
      =ᵐ[(compactTimeMeasure g.T).prod (volume : Measure (ℝ×ℝ))]
    wholeSpaceCalibratedFlux (S.centeredDensity L)
      (fun w=>g.timeV (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2))) := by
  have h:=centeredSpaceTimeField_congr_ae (compactTimeMeasure g.T)
    g.initial.Lx g.initial.Ly _ _ (S.actual_calibratedFlux_eq_fibre_quotient L)
  filter_upwards [h] with w hw
  exact hw.trans (centeredSpaceTimeField_calibratedFlux _ _ _ _ w)

end ClassicalSelectedFiniteDensitySequence
namespace OriginalLSVCoefficientValues

theorem original_centered_timeVariance (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (n : ℕ) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (w : ℝ×(ℝ×ℝ)) :
    let g:=d.classicalScalarCurve hT n lam hlam μ₀
    g.timeV (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2))=
      originalVarianceApproximation d.T n d.ell w := by
  dsimp only
  change originalVarianceApproximation d.T n d.ell
    (w.1,(w.2.1+(2*driftTorusRadius n)/2-(2*driftTorusRadius n)/2,
      w.2.2+(2*driftTorusRadius n)/2-(2*driftTorusRadius n)/2))=_
  simp only [add_sub_cancel_right]

/-- The concrete approximation flux in physical coordinates is exactly the
centred periodic flux carried by the constructed density. -/
theorem periodicEntropyFamily_centered_calibratedFlux (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) :
    let F:=d.periodicEntropyFamily hT lam hlam μ₀
    let g:=d.classicalScalarCurve hT n lam hlam μ₀
    centeredSpaceTimeField g.initial.Lx g.initial.Ly
      (fun w=>g.limitCalibratedFlux (F.limit n).density ((w.1,w.2.1),w.2.2))
      =ᵐ[(compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))]
    wholeSpaceCalibratedFlux (d.periodicEntropyFamilyDensity hT lam hlam μ₀ n)
      (originalVarianceApproximation d.T n d.ell) := by
  intro F g
  have hh:=(F.systems n).centered_actual_calibratedFlux (F.limit n)
  have he : (fun w=>g.timeV (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2)))=
      originalVarianceApproximation d.T n d.ell :=
    funext (fun w=>d.original_centered_timeVariance hT n lam hlam μ₀ w)
  rw [he] at hh
  exact hh

end OriginalLSVCoefficientValues
end
end LSV
