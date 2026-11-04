import LSV.Classical.OriginalPriceWeightMoment
import LSV.Classical.CenteredPerspectiveWeight
import LSV.Classical.CenteredCalibratedFluxIdentity

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The actual weak-density multiplier equals the quotient computed from
its own fibre integrals. This uses the proved marginal identity, not a new
choice of the conditional moments. -/
theorem rawPricePerspectiveMultiplier_eq_rectangle (L : S.StrongDensityLimit) :
    S.rawPricePerspectiveMultiplier L=ᵐ[S.occupationBase]
      rectanglePerspectiveWeight g.initial.Ly L.density g.timeV := by
  have hpm:=S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have hpm' : ∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      (∫ y in Icc 0 g.initial.Ly,L.density (w.1.1,(w.1.2,y)))=g.q w.1 :=
    Measure.quasiMeasurePreserving_fst.ae hpm
  have hm:=measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have hh:=(MeasurePreserving.symm MeasurableEquiv.prodAssoc hm).quasiMeasurePreserving.ae hpm'
  have he : activeTimeMeasure g.T=compactTimeMeasure g.T:=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
  change ∀ᵐ w ∂(activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly),
    (∫ y in Icc 0 g.initial.Ly,L.density (w.1,(w.2.1,y)))=g.q (w.1,w.2.1) at hh
  rw [he] at hh
  filter_upwards [hh] with w hw
  unfold rectanglePerspectiveWeight
  rw [hw]
  change (1+((_/g.q (w.1,w.2.1))*(_/g.q (w.1,w.2.1))-1))/
      (g.timeV w/(_/g.q (w.1,w.2.1)))=_
  dsimp only [Calibration.moment,ClassicalPeriodicScalarCurve.limitAssociatedDensity,
    ClassicalPeriodicScalarCurve.limitAssociatedVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- Arbitrary functions of the actual perspective multiplier transfer
exactly after multiplication by the SAME centered density. -/
theorem centered_rawPricePerspective_transform (L : S.StrongDensityLimit) (f : ℝ→ℝ) :
    (fun w=>f (S.rawPricePerspectiveMultiplier L (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2)))*
      S.centeredDensity L w)
    =ᵐ[(compactTimeMeasure g.T).prod (volume : Measure (ℝ×ℝ))]
    (fun w=>f (wholeSpacePerspectiveWeight (S.centeredDensity L)
      (fun u=>g.timeV (u.1,u.2+(g.initial.Lx/2,g.initial.Ly/2))) w)*S.centeredDensity L w) := by
  have he : (fun w=>f (S.rawPricePerspectiveMultiplier L w)*L.density w)
      =ᵐ[S.occupationBase]
      (fun w=>f (rectanglePerspectiveWeight g.initial.Ly L.density g.timeV w)*L.density w) :=
    (S.rawPricePerspectiveMultiplier_eq_rectangle L).mono (fun w hw=>by dsimp only; rw [hw])
  have hh:=centeredSpaceTimeField_congr_ae (compactTimeMeasure g.T) g.initial.Lx g.initial.Ly _ _ he
  filter_upwards [hh] with w hw
  rw [centeredSpaceTimeField_mul,centeredSpaceTimeField_perspectiveWeight_transform] at hw
  exact hw

end ClassicalSelectedFiniteDensitySequence
namespace OriginalLSVCoefficientValues

theorem periodicEntropyFamily_price_weight_transform
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ) (f : ℝ→ℝ) :
    (fun w=>f (d.periodicEntropyFamilyPriceMultiplier hT lam hlam μ₀ n w)*
      d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w)
    =ᵐ[(compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))]
    (fun w=>f (wholeSpacePerspectiveWeight (d.periodicEntropyFamilyDensity hT lam hlam μ₀ n)
      (originalVarianceApproximation d.T n d.ell) w)*d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w) := by
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  let g:=d.classicalScalarCurve hT n lam hlam μ₀
  have he : (fun w=>g.timeV (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2)))=
      originalVarianceApproximation d.T n d.ell :=
    funext (fun w=>d.original_centered_timeVariance hT n lam hlam μ₀ w)
  have hc : (g.initial.Lx/2,g.initial.Ly/2)=(driftTorusRadius n,driftTorusRadius n) := by
    change ((2*driftTorusRadius n)/2,(2*driftTorusRadius n)/2)=_
    congr 1 <;> ring
  have hh:=(F.systems n).centered_rawPricePerspective_transform (F.limit n) f
  rw [he,hc] at hh
  exact hh

/-- Discharge the auxiliary weight budget for the concrete G0 family. -/
theorem periodicEntropyFamily_perspective_weight_square
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ))) :
    ∃ B : ℝ,0≤B ∧ ∀ n,
      Integrable (fun w=>|wholeSpacePerspectiveWeight
        (d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n)
        (originalVarianceApproximation d.T n d.ell) w|^(2:ℝ)*
          d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n w)
        ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
      (∫ w,|wholeSpacePerspectiveWeight
        (d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n)
        (originalVarianceApproximation d.T n d.ell) w|^(2:ℝ)*
          d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n w
        ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))≤B := by
  obtain ⟨B,hB,hb⟩:=d.periodicEntropyFamily_centered_price_weight_square hT lam hlam μ₀ hi₀
  refine ⟨B,hB,?_⟩
  intro n
  have he:=d.periodicEntropyFamily_price_weight_transform hT lam hlam.le μ₀ n (fun z=>|z|^(2:ℝ))
  exact ⟨(hb n).1.congr he,(integral_congr_ae he).symm.le.trans (hb n).2⟩

/-- The perspective coefficient converges for the SAME global density,
with no weight budget or score convergence left as an input. -/
theorem WholeSpaceDensityCurve.priceWeight_tendsto_of_original
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceFluxCore C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ))) :
    Integrable (fun w=>wholeSpacePerspectiveWeight C.density (fun u=>Real.exp (d.ell u)) w*C.density w)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
    Tendsto (fun n=>∫ w,
      |wholeSpacePerspectiveWeight
        (d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n))
        (originalVarianceApproximation d.T (C.subsequence n) d.ell) w*
          d.periodicEntropyFamilyDensity hT lam hlam μ₀ (C.subsequence n) w-
        wholeSpacePerspectiveWeight C.density (fun u=>Real.exp (d.ell u)) w*C.density w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) := by
  obtain ⟨B,_,hb⟩:=d.periodicEntropyFamily_perspective_weight_square hT lam hlampos μ₀ hi₀
  exact C.priceWeight_tendsto H hlampos hi₀ B
    (fun n=>(hb (C.subsequence n)).1) (fun n=>(hb (C.subsequence n)).2)

end OriginalLSVCoefficientValues
end
end LSV
