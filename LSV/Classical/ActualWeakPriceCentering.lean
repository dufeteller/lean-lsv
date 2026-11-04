import LSV.Classical.ActualWeakPriceQuotient
import LSV.AEProductEquality
import LSV.CenteredQuotientAlgebra

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem rawCalibratedPriceDerivative_slice_measurable (L : S.StrongDensityLimit)
    (D : ℝ × (ℝ × ℝ) → ℝ) (t : ℝ)
    (hp : AEStronglyMeasurable (fun z => L.density (t,z)) (rectangleMeasure g.initial.Lx g.initial.Ly))
    (hD : AEStronglyMeasurable (fun z => D (t,z)) (rectangleMeasure g.initial.Lx g.initial.Ly)) :
    AEStronglyMeasurable (fun z => S.rawCalibratedPriceDerivative L D (t,z))
      (rectangleMeasure g.initial.Lx g.initial.Ly) := by
  have hV := (g.coeff t).sV.continuous.aestronglyMeasurable (μ:=rectangleMeasure g.initial.Lx g.initial.Ly)
  have hVx := (smooth_partialX _ (g.coeff t).sV).continuous.aestronglyMeasurable
    (μ:=rectangleMeasure g.initial.Lx g.initial.Ly)
  have hN := hV.mul hp
  have hND := (hVx.mul hp).add (hV.mul hD)
  have hA : AEStronglyMeasurable (fun z : ℝ × ℝ => S.rawVarianceMoment L (t,z.1))
      (rectangleMeasure g.initial.Lx g.initial.Ly) := hN.integral_prod_right'.comp_fst
  have hAD : AEStronglyMeasurable (fun z : ℝ × ℝ => S.rawVarianceMomentDerivative L D (t,z.1))
      (rectangleMeasure g.initial.Lx g.initial.Ly) := hND.integral_prod_right'.comp_fst
  have hq : AEStronglyMeasurable (fun z : ℝ × ℝ => g.q (t,z.1))
      (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    (g.continuous_q.comp (continuous_const.prodMk continuous_fst)).aestronglyMeasurable
  have hqx : AEStronglyMeasurable (fun z : ℝ × ℝ => g.qx (t,z.1))
      (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    (g.continuous_qx.comp (continuous_const.prodMk continuous_fst)).aestronglyMeasurable
  exact ae_real_div (((hqx.mul hN).add (hq.mul hND)).mul hA |>.sub ((hq.mul hN).mul hAD))
    (hA.pow 2)

/-- The actual covariance mean equals the V_x-weighted marginal divided by
A, including the A=0 case. Only the already known positivity of q is used. -/
theorem limitCovarianceMeanField_eq_raw (L : S.StrongDensityLimit) (t x : ℝ)
    (hq : g.q (t,x) ≠ 0) :
    S.limitCovarianceMeanField L (t,x)=
      (∫ y in Icc 0 g.initial.Ly,partialX (g.coeff t).V (x,y)*L.density (t,(x,y)))/
        S.rawVarianceMoment L (t,x) := by
  have he (y : ℝ) : g.timeV (t,(x,y))*g.timeLogX (t,(x,y))=
      partialX (g.coeff t).V (x,y) := by
    dsimp [ClassicalPeriodicScalarCurve.timeV,ClassicalPeriodicScalarCurve.timeLogX]
    field_simp [ne_of_gt ((g.coeff t).pV (x,y))]
  simp only [limitCovarianceMeanField,limitSourceMoment,he]
  change (_/g.q (t,x))/(S.rawVarianceMoment L (t,x)/g.q (t,x))=_
  by_cases hA : S.rawVarianceMoment L (t,x)=0
  · simp [hA]
  · field_simp

/-- Marginal integration of the constructed raw p_x gives the already
constructed q_x, for the same density and time slices. -/
theorem actual_raw_price_marginal_derivative (L : S.StrongDensityLimit)
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0)) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      (fun x => ∫ y in Icc 0 g.initial.Ly,D (t,(x,y))) =ᵐ[volume.restrict (Icc 0 g.initial.Lx)]
        (fun x => g.qx (t,x)) := by
  have hf := periodic_price_full_weak_fibres g.T g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy L.density D hw
  have hm := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  filter_upwards [hw.1.prod_right_ae,hw.2.1.prod_right_ae,
    Measure.ae_ae_of_ae_prod hf,Measure.ae_ae_of_ae_prod hm] with t hp hD hf hm
  apply periodic_raw_marginal_derivative g.initial.Lx g.initial.Ly g.initial.hLx _ _ _ _ hp hD hf
  · exact periodic_interval_weak_of_smooth g.initial.Lx g.initial.hLx
      (fun x => g.q (t,x)) (fun x => g.qx (t,x)) (g.smooth_q_slice t)
      (g.q_slice_derivative t) (by simpa only [zero_add] using g.periodic_q t 0)
  · exact hm

/-- Variance-weighted raw price derivative mean. Its construction precedes
all centered-score estimates. -/
def rawPriceDerivativeMean (L : S.StrongDensityLimit) (D : ℝ × (ℝ × ℝ) → ℝ)
    (tx : ℝ × ℝ) : ℝ :=
  (∫ y in Icc 0 g.initial.Ly,(g.coeff tx.1).V (tx.2,y)*D (tx.1,(tx.2,y)))/
    S.rawVarianceMoment L tx

namespace DissipationRepresentative
variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Equality on the spatial product measure, with the measurability needed
for reversing Fubini explicitly derived. -/
theorem actual_price_quotient_derivative_rect
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0)) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      (fun z => r.Dx (t,z)) =ᵐ[rectangleMeasure g.initial.Lx g.initial.Ly]
        (fun z => S.rawCalibratedPriceDerivative L D (t,z)) := by
  filter_upwards [r.actual_price_quotient_derivative_identification D hw,
    hw.1.prod_right_ae,hw.2.1.prod_right_ae,r.wx.2.1.prod_right_ae] with t he hp hD hDx
  have hm := S.rawCalibratedPriceDerivative_slice_measurable L D t hp.aestronglyMeasurable hD.aestronglyMeasurable
  have hs := ae_eq_prod_of_ae_fibres (volume.restrict (Icc 0 g.initial.Ly))
    (volume.restrict (Icc 0 g.initial.Lx)) hDx.aestronglyMeasurable.prod_swap.aemeasurable
    hm.prod_swap.aemeasurable he
  have hh := (Measure.measurePreserving_swap (μ:=volume.restrict (Icc 0 g.initial.Lx))
    (ν:=volume.restrict (Icc 0 g.initial.Ly))).quasiMeasurePreserving.ae hs
  filter_upwards [hh] with z hz
  exact hz

/-- Exact centered price derivative of the same density and flux. The
conditional centering is computed from the raw p_x; it is not an additional
weak derivative or conditional-moment hypothesis. -/
theorem actual_price_centered_score_identity
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hz : ∀ w,L.density w=0 → D w=0) :
    ∀ᵐ t ∂activeTimeMeasure g.T,∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,
      r.centeredDx (t,z)=S.limitCenteredPriceDensity L (t,z)*
        (D (t,z)/L.density (t,z)-S.rawPriceDerivativeMean L D (t,z.1)) := by
  filter_upwards [r.actual_price_quotient_derivative_rect D hw,
    hw.1.prod_right_ae,hw.2.1.prod_right_ae,ae_restrict_mem measurableSet_Ioc]
    with t he hp hD ht
  have hbounded (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
      ∃ C,∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,‖F z‖≤C := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
    exact ⟨C,(rectangleMeasure_ae_mem _ _).mono (fun z hz => hC z hz)⟩
  obtain ⟨C,hC⟩ := hbounded (g.coeff t).V (g.coeff t).sV.continuous
  obtain ⟨B,hB⟩ := hbounded (partialX (g.coeff t).V) (smooth_partialX _ (g.coeff t).sV).continuous
  have hiB := hp.bdd_mul (smooth_partialX _ (g.coeff t).sV).continuous.aestronglyMeasurable hB
  have hiC := hD.bdd_mul (g.coeff t).sV.continuous.aestronglyMeasurable hC
  have hsplit : ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),
      S.rawVarianceMomentDerivative L D (t,x)=
        (∫ y in Icc 0 g.initial.Ly,partialX (g.coeff t).V (x,y)*L.density (t,(x,y)))+
        (∫ y in Icc 0 g.initial.Ly,(g.coeff t).V (x,y)*D (t,(x,y))) := by
    filter_upwards [hiB.prod_right_ae,hiC.prod_right_ae] with x hx hy
    exact integral_add hx hy
  filter_upwards [he,Measure.quasiMeasurePreserving_fst.ae hsplit] with z he hzsplit
  have hq := ne_of_gt (g.positive_q t ⟨ht.1.le,ht.2⟩ z.1)
  have hn := S.limitCovarianceMeanField_eq_raw L t z.1 hq
  change r.Dx (t,z)-S.limitCenteredPriceShift L (t,z)*S.limitCenteredPriceDensity L (t,z)=_
  rw [he,S.limitCenteredPriceDensity_eq_raw_quotient L]
  change S.rawCalibratedPriceDerivative L D (t,z)-
    (g.qx (t,z.1)/g.q (t,z.1)+g.timeLogX (t,z)-S.limitCovarianceMeanField L (t,z.1))*
      (g.q (t,z.1)*((g.coeff t).V z*L.density (t,z))/S.rawVarianceMoment L (t,z.1))=_
  rw [hn]
  dsimp only [rawCalibratedPriceDerivative,ClassicalPeriodicScalarCurve.timeLogX,
    rawPriceDerivativeMean]
  rw [hzsplit]
  exact centered_quotient_derivative_identity _ _ _ _ _ _ _ _ _ hq
    (ne_of_gt ((g.coeff t).pV z)) (hz (t,z))

end DissipationRepresentative
end ClassicalSelectedFiniteDensitySequence
end
end LSV
