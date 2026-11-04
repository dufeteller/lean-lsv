import LSV.WeakTorusCalibratedQuotient
import LSV.Classical.ActualWeakPriceRoot

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Actual variance marginal, before division by the scalar marginal. -/
def rawVarianceMoment (L : S.StrongDensityLimit) (tx : ℝ × ℝ) : ℝ :=
  periodicVarianceMoment g.initial.Ly (fun z => L.density (tx.1,z)) (g.coeff tx.1).V tx.2

def rawVarianceMomentDerivative (L : S.StrongDensityLimit) (D : ℝ × (ℝ × ℝ) → ℝ)
    (tx : ℝ × ℝ) : ℝ :=
  periodicVarianceMomentDerivative g.initial.Ly (fun z => L.density (tx.1,z))
    (fun z => D (tx.1,z)) (g.coeff tx.1).V (partialX (g.coeff tx.1).V) tx.2

/-- The quotient derivative computed from a genuinely constructed raw price
weak derivative. No derivative of the conditional mean is supplied. -/
def rawCalibratedPriceDerivative (L : S.StrongDensityLimit)
    (D : ℝ × (ℝ × ℝ) → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  let N := (g.coeff w.1).V w.2*L.density w
  let ND := partialX (g.coeff w.1).V w.2*L.density w+(g.coeff w.1).V w.2*D w
  let A := S.rawVarianceMoment L (w.1,w.2.1)
  let AD := S.rawVarianceMomentDerivative L D (w.1,w.2.1)
  ((g.qx (w.1,w.2.1)*N+g.q (w.1,w.2.1)*ND)*A-
    (g.q (w.1,w.2.1)*N)*AD)/A^2

/-- Pointwise algebra of the actual calibrated field; zero denominators use
Lean's common total-division convention on both sides. -/
theorem limitCenteredPriceDensity_eq_raw_quotient (L : S.StrongDensityLimit)
    (t : ℝ) (z : ℝ × ℝ) :
    S.limitCenteredPriceDensity L (t,z)=
      g.q (t,z.1)*((g.coeff t).V z*L.density (t,z))/S.rawVarianceMoment L (t,z.1) := by
  simp only [limitCenteredPriceDensity,ClassicalPeriodicScalarCurve.limitCalibratedFlux,
    Calibration.flux,Calibration.conditionalMoment,Calibration.moment,
    ClassicalPeriodicScalarCurve.limitAssociatedDensity,
    ClassicalPeriodicScalarCurve.limitAssociatedVariance,ClassicalPeriodicScalarCurve.timeV,
    rawVarianceMoment,periodicVarianceMoment,periodicVarianceNumerator]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- All genuine product, marginal and quotient differentiations for the
actual weak density on a common time slice. Fixed-torus positive minima are
derived from the coefficients and scalar marginal; no inverse moment or
conditional derivative is added as an assumption. -/
theorem actual_calibrated_price_weak_fibres (L : S.StrongDensityLimit)
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0)) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      HasPeriodicIntervalWeakDerivative g.initial.Lx
        (fun x => S.rawVarianceMoment L (t,x))
        (fun x => S.rawVarianceMomentDerivative L D (t,x)) ∧
      (∀ᵐ y ∂volume.restrict (Icc 0 g.initial.Ly),
        HasPeriodicIntervalWeakDerivative g.initial.Lx
          (fun x => S.limitCenteredPriceDensity L (t,(x,y)))
          (fun x => S.rawCalibratedPriceDerivative L D (t,(x,y)))) := by
  have hf := periodic_price_full_weak_fibres g.T g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy L.density D hw
  have hm := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  obtain ⟨qmin,_,hqmin,_,hqb⟩ := positive_periodic_cylinder_bounds g.T g.initial.Lx
    g.initial.hLx g.q g.continuous_q g.positive_q g.periodic_q
  filter_upwards [hw.1.prod_right_ae,hw.2.1.prod_right_ae,
    Measure.ae_ae_of_ae_prod hp0,Measure.ae_ae_of_ae_prod hf,
    Measure.ae_ae_of_ae_prod hm,ae_restrict_mem measurableSet_Ioc]
    with t hpt hDt hp0t hft hmt ht
  let V := (g.coeff t).V
  have hnonempty : (Icc (0:ℝ) g.initial.Lx ×ˢ Icc (0:ℝ) g.initial.Ly).Nonempty :=
    ⟨(0,0),⟨⟨le_rfl,g.initial.hLx.le⟩,⟨le_rfl,g.initial.hLy.le⟩⟩⟩
  obtain ⟨zmin,hzmin,hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    hnonempty (g.coeff t).sV.continuous.continuousOn
  have hq := periodic_interval_weak_of_smooth g.initial.Lx g.initial.hLx
    (fun x => g.q (t,x)) (fun x => g.qx (t,x)) (g.smooth_q_slice t)
    (g.q_slice_derivative t) (by simpa only [zero_add] using g.periodic_q t 0)
  have hVp : ∀ y,V (g.initial.Lx,y)=V (0,y) := by
    intro y
    have hh := (g.coeff t).per_V.1 y 0
    simpa only [g.coeffLx t,zero_add] using hh
  have hh := periodic_calibrated_quotient_weak_fibres g.initial.Lx g.initial.Ly g.initial.hLx
    (fun z => L.density (t,z)) (fun z => D (t,z)) V (partialX V)
    (fun x => g.q (t,x)) (fun x => g.qx (t,x)) hpt hDt hp0t hft
    (g.coeff t).sV.continuous (smooth_partialX V (g.coeff t).sV).continuous
    (fun y => (g.coeff t).sV.comp (contDiff_id.prodMk contDiff_const))
    (smooth_slice_derivative_x V (g.coeff t).sV) hVp hq hmt
    (V zmin) qmin ((g.coeff t).pV zmin) hqmin
    (fun z hz => hmin hz) (fun x _ => (hqb t ⟨ht.1.le,ht.2⟩ x).1)
  refine ⟨hh.1,?_⟩
  filter_upwards [hh.2] with y hy
  simpa only [S.limitCenteredPriceDensity_eq_raw_quotient L,
    rawCalibratedPriceDerivative,rawVarianceMoment,rawVarianceMomentDerivative,
    periodicVarianceNumerator,periodicVarianceNumeratorDerivative] using hy

namespace DissipationRepresentative
variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- The quotient derivative and the variational derivative of the same
calibrated density coincide. This identity is obtained from uniqueness of
weak derivatives, not assumed as a flux formula. -/
theorem actual_price_quotient_derivative_identification
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0)) :
    ∀ᵐ t ∂activeTimeMeasure g.T,∀ᵐ y ∂volume.restrict (Icc 0 g.initial.Ly),
      (fun x => r.Dx (t,(x,y))) =ᵐ[volume.restrict (Icc 0 g.initial.Lx)]
        (fun x => S.rawCalibratedPriceDerivative L D (t,(x,y))) := by
  have hf := periodic_price_full_weak_fibres g.T g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy (S.limitCenteredPriceDensity L) r.Dx r.wx
  filter_upwards [S.actual_calibrated_price_weak_fibres L D hw,
    Measure.ae_ae_of_ae_prod hf] with t ht hrt
  filter_upwards [ht.2,hrt] with y hy hry
  exact hry.derivative_unique hy g.initial.hLx

end DissipationRepresentative
end ClassicalSelectedFiniteDensitySequence
end
end LSV
