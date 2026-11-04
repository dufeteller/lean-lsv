import LSV.WeakTorusFullFibres

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The numerator and its actual derivative, before conditional normalization. -/
def periodicVarianceNumerator (p V : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := V z*p z
def periodicVarianceNumeratorDerivative (p D V Vx : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  Vx z*p z+V z*D z

def periodicVarianceMoment (Ly : ℝ) (p V : ℝ × ℝ → ℝ) (x : ℝ) :=
  ∫ y in Icc 0 Ly,periodicVarianceNumerator p V (x,y)
def periodicVarianceMomentDerivative (Ly : ℝ) (p D V Vx : ℝ × ℝ → ℝ) (x : ℝ) :=
  ∫ y in Icc 0 Ly,periodicVarianceNumeratorDerivative p D V Vx (x,y)

/-- Marginal differentiation and the calibrated quotient rule are obtained
from a raw weak derivative of p. Bounds below are only fixed-torus bounds on
V and q, not moments or differentiability assumptions on the conditional mean. -/
theorem periodic_calibrated_quotient_weak_fibres
    (Lx Ly : ℝ) (hLx : 0<Lx)
    (p D V Vx : ℝ × ℝ → ℝ) (q dq : ℝ → ℝ)
    (hp : Integrable p (rectangleMeasure Lx Ly))
    (hD : Integrable D (rectangleMeasure Lx Ly))
    (hp0 : ∀ᵐ z ∂rectangleMeasure Lx Ly,0≤p z)
    (hwp : ∀ᵐ y ∂volume.restrict (Icc 0 Ly),
      HasPeriodicIntervalWeakDerivative Lx (fun x => p (x,y)) (fun x => D (x,y)))
    (hV : Continuous V) (hVx : Continuous Vx)
    (hVs : ∀ y,ContDiff ℝ ∞ (fun x => V (x,y)))
    (hVd : ∀ x y,HasDerivAt (fun z => V (z,y)) (Vx (x,y)) x)
    (hVp : ∀ y,V (Lx,y)=V (0,y))
    (hq : HasPeriodicIntervalWeakDerivative Lx q dq)
    (hm : (fun x => ∫ y in Icc 0 Ly,p (x,y)) =ᵐ[volume.restrict (Icc 0 Lx)] q)
    (vmin qmin : ℝ) (hvmin : 0<vmin) (hqmin : 0<qmin)
    (hVmin : ∀ z∈Icc 0 Lx ×ˢ Icc 0 Ly,vmin≤V z)
    (hqminb : ∀ x∈Icc 0 Lx,qmin≤q x) :
    HasPeriodicIntervalWeakDerivative Lx (periodicVarianceMoment Ly p V)
      (periodicVarianceMomentDerivative Ly p D V Vx) ∧
    (∀ᵐ y ∂volume.restrict (Icc 0 Ly),
      HasPeriodicIntervalWeakDerivative Lx
        (fun x => q x*periodicVarianceNumerator p V (x,y)/periodicVarianceMoment Ly p V x)
        (fun x =>
          ((dq x*periodicVarianceNumerator p V (x,y)+
              q x*periodicVarianceNumeratorDerivative p D V Vx (x,y))*periodicVarianceMoment Ly p V x-
            (q x*periodicVarianceNumerator p V (x,y))*periodicVarianceMomentDerivative Ly p D V Vx x)/
              (periodicVarianceMoment Ly p V x)^2)) := by
  have hbounded (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
      ∃ C,∀ᵐ z ∂rectangleMeasure Lx Ly,‖F z‖≤C := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
    exact ⟨C,(rectangleMeasure_ae_mem Lx Ly).mono (fun z hz => hC z hz)⟩
  obtain ⟨C,hC⟩ := hbounded V hV
  obtain ⟨B,hB⟩ := hbounded Vx hVx
  have hN : Integrable (periodicVarianceNumerator p V) (rectangleMeasure Lx Ly) :=
    hp.bdd_mul hV.aestronglyMeasurable hC
  have hND : Integrable (periodicVarianceNumeratorDerivative p D V Vx) (rectangleMeasure Lx Ly) :=
    (hp.bdd_mul hVx.aestronglyMeasurable hB).add (hD.bdd_mul hV.aestronglyMeasurable hC)
  have hNw : ∀ᵐ y ∂volume.restrict (Icc 0 Ly),
      HasPeriodicIntervalWeakDerivative Lx (fun x => periodicVarianceNumerator p V (x,y))
        (fun x => periodicVarianceNumeratorDerivative p D V Vx (x,y)) := by
    filter_upwards [hwp] with y hy
    have hVw := periodic_interval_weak_of_smooth Lx hLx (fun x => V (x,y))
      (fun x => Vx (x,y)) (hVs y) (fun x => hVd x y) (hVp y)
    exact hVw.mul hy hLx
  have hAw := periodic_interval_weak_marginal (volume.restrict (Icc 0 Ly)) Lx
    (periodicVarianceNumerator p V) (periodicVarianceNumeratorDerivative p D V Vx) hN hND hNw
  have hAmin : ∀ᵐ x ∂volume.restrict (Icc 0 Lx),vmin*qmin≤periodicVarianceMoment Ly p V x := by
    filter_upwards [hp.prod_right_ae,hN.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,hm,
      ae_restrict_mem measurableSet_Icc] with x hpx hNx hpos hmx hx
    have hi := integral_mono_ae (hpx.const_mul vmin) hNx (by
      filter_upwards [hpos,ae_restrict_mem measurableSet_Icc] with y hpy hy
      exact mul_le_mul_of_nonneg_right (hVmin (x,y) ⟨hx,hy⟩) hpy)
    rw [integral_const_mul,hmx] at hi
    exact (mul_le_mul_of_nonneg_left (hqminb x hx) hvmin.le).trans hi
  refine ⟨hAw,?_⟩
  filter_upwards [hNw] with y hy
  exact (hq.mul hy hLx).div hAw hLx (vmin*qmin) (mul_pos hvmin hqmin) hAmin

/-- Two derivatives of the same periodic weak function coincide. This allows
the directly computed quotient derivative to be identified with the derivative
constructed variationally from the entropy dissipation. -/
theorem HasPeriodicIntervalWeakDerivative.derivative_unique
    {L : ℝ} {p D E : ℝ → ℝ}
    (hD : HasPeriodicIntervalWeakDerivative L p D)
    (hE : HasPeriodicIntervalWeakDerivative L p E) (hL : 0<L) :
    D =ᵐ[volume.restrict (Icc 0 L)] E := by
  obtain ⟨P,hpP,hP,_,hdP⟩ := hD.ac_representative hL
  obtain ⟨Q,hpQ,hQ,_,hdQ⟩ := hE.ac_representative hL
  have hPc : ContinuousOn P (Icc 0 L) := by simpa only [uIcc_of_le hL.le] using hP.continuousOn
  have hQc : ContinuousOn Q (Icc 0 L) := by simpa only [uIcc_of_le hL.le] using hQ.continuousOn
  have he := Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hL) (hpP.symm.trans hpQ) hPc hQc
  have hmem : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) L),x∈Ioo 0 L := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hdP,hdQ,hmem] with x hp hq hx
  have hev : P =ᶠ[𝓝 x] Q := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact he (Ioo_subset_Icc_self hy)
  exact hp.deriv.symm.trans (hev.deriv_eq.trans hq.deriv)

/-- Changing representatives preserves the full periodic weak identity. -/
theorem HasPeriodicIntervalWeakDerivative.congr
    {L : ℝ} {p D p' D' : ℝ → ℝ}
    (h : HasPeriodicIntervalWeakDerivative L p D)
    (hp : p =ᵐ[volume.restrict (Icc 0 L)] p')
    (hD : D =ᵐ[volume.restrict (Icc 0 L)] D') :
    HasPeriodicIntervalWeakDerivative L p' D' := by
  refine ⟨h.1.congr hp,h.2.1.congr hD,?_⟩
  intro G hG hper
  calc
    _ = ∫ y in Icc 0 L,D y*G y := integral_congr_ae (hD.symm.mono (fun y hy => congrArg (fun v : ℝ => v*G y) hy))
    _ = -(∫ y in Icc 0 L,p y*deriv G y) := h.2.2 G hG hper
    _ = _ := congrArg Neg.neg (integral_congr_ae (hp.mono (fun y hy => congrArg (fun v : ℝ => v*deriv G y) hy)))

/-- The integral of the raw price derivative is the actual derivative of
q; this is proved from the weak marginal identity. -/
theorem periodic_raw_marginal_derivative
    (Lx Ly : ℝ) (hLx : 0<Lx) (p D : ℝ × ℝ → ℝ) (q dq : ℝ → ℝ)
    (hp : Integrable p (rectangleMeasure Lx Ly))
    (hD : Integrable D (rectangleMeasure Lx Ly))
    (hwp : ∀ᵐ y ∂volume.restrict (Icc 0 Ly),
      HasPeriodicIntervalWeakDerivative Lx (fun x => p (x,y)) (fun x => D (x,y)))
    (hq : HasPeriodicIntervalWeakDerivative Lx q dq)
    (hm : (fun x => ∫ y in Icc 0 Ly,p (x,y)) =ᵐ[volume.restrict (Icc 0 Lx)] q) :
    (fun x => ∫ y in Icc 0 Ly,D (x,y)) =ᵐ[volume.restrict (Icc 0 Lx)] dq := by
  have hh := periodic_interval_weak_marginal (volume.restrict (Icc 0 Ly)) Lx p D hp hD hwp
  exact (hh.congr hm Filter.EventuallyEq.rfl).derivative_unique hq hLx

end
end LSV
