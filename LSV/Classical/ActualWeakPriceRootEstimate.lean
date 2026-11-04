import LSV.Classical.ActualWeakPriceEnergy

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Exact inverse calibrated-weight moment retained in the price estimate. -/
def priceRootInverseMoment (L : S.StrongDensityLimit) (rExp t : ℝ) : ℝ :=
  ∫ z,L.density (t,z)*(S.actualPriceWeight L (t,z))^(-(rExp/(2-rExp)))
    ∂rectangleMeasure g.initial.Lx g.initial.Ly

def scalarScorePowerMoment (_ : ClassicalSelectedFiniteDensitySequence g) (rExp t : ℝ) : ℝ :=
  ∫ x in Icc 0 g.initial.Lx,g.q (t,x)*|g.qx (t,x)/g.q (t,x)|^rExp

namespace DissipationRepresentative
variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Quantitative price estimate for the same raw weak derivative. Its
construction budget is used only for fixed-torus integrability; the bound
itself contains solely the scalar score, actual total dissipation and the
exact moment beta=r/(2-r), with no torus minimum of V. -/
theorem actual_weak_price_root_slice_estimate (hg : g.SmoothFactorTimeProfile)
    (D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hz : ∀ w,L.density w=0 → D w=0)
    (hD2 : Integrable (fun w => (D w)^2/L.density w)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly))
    (rExp : ℝ) (hr : 1<rExp) (hr2 : rExp<2)
    (amin : ℝ) (hmin : 0<amin) (ha : ∀ t∈Icc 0 g.T,∀ x,amin≤g.a (t,x)) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      Integrable (fun z => |rootGradient (1/rExp) (L.density (t,z)) (D (t,z))|^rExp)
        (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
      (∫ z,|rootGradient (1/rExp) (L.density (t,z)) (D (t,z))|^rExp
        ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤
        (1/rExp)^rExp*(3:ℝ)^rExp*(S.scalarScorePowerMoment rExp t+
          2*(r.timeEnergy t/amin)^(rExp/2)*(S.priceRootInverseMoment L rExp t)^(1-rExp/2)) := by
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  have hβ := (root_exponent_parameters rExp hr hr2).2.2.le
  have hmass := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  filter_upwards [hw.1.prod_right_ae,hw.2.1.prod_right_ae,hD2.prod_right_ae,
    Measure.ae_ae_of_ae_prod hp0,Measure.ae_ae_of_ae_prod hmass,
    S.actual_raw_price_marginal_derivative L D hw,
    r.actual_centered_price_score_energy hg D hw hz amin hmin ha,
    S.actualPriceWeight_positive hg L,S.actualPriceWeight_inverse_power_integrable hg L _ hβ,
    ae_restrict_mem measurableSet_Ioc]
    with t hp hD hD2 hp0 hmass hmargin hE hW hM ht
  let σ : ℝ × ℝ → ℝ := fun z => D (t,z)/L.density (t,z)
  let m : ℝ → ℝ := fun x => S.rawPriceDerivativeMean L D (t,x)
  have hDscore (z : ℝ × ℝ) : D (t,z)=L.density (t,z)*σ z :=
    weak_score_identity _ _ (hz (t,z))
  have hσp : Integrable (fun z => σ z*L.density (t,z)) (rectangleMeasure g.initial.Lx g.initial.Ly) := by
    apply hD.congr
    exact ae_of_all _ (fun z => (hDscore z).trans (mul_comm _ _))
  have hσmean : ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),
      (∫ y in Icc 0 g.initial.Ly,σ (x,y)*L.density (t,(x,y)))=
        g.q (t,x)*(g.qx (t,x)/g.q (t,x)) := by
    filter_upwards [hmargin] with x hx
    have hh : (∫ y in Icc 0 g.initial.Ly,σ (x,y)*L.density (t,(x,y)))=g.qx (t,x) := by
      rw [← hx]
      apply integral_congr_ae
      exact ae_of_all _ (fun y => (mul_comm _ _).trans (hDscore (x,y)).symm)
    rw [hh]
    field_simp [ne_of_gt (g.positive_q t ⟨ht.1.le,ht.2⟩ x)]
  have hσ2 : Integrable (fun z => L.density (t,z)*1*(σ z)^2)
      (rectangleMeasure g.initial.Lx g.initial.Ly) := by
    apply hD2.congr
    apply ae_of_all
    intro z
    by_cases hpz : L.density (t,z)=0
    · simp [hpz,hz (t,z) hpz]
    · dsimp [σ]; field_simp
  have hσr : Integrable (fun z => |σ z|^rExp*L.density (t,z))
      (rectangleMeasure g.initial.Lx g.initial.Ly) := by
    have hi := integrable_weighted_score_power (fun z => L.density (t,z)) (fun _ => 1) σ rExp
      (by linarith) hr2 hp0 (ae_of_all _ (fun _ => by norm_num)) hσ2
      (by simpa only [Real.one_rpow,mul_one] using hp)
    simpa only [mul_comm] using hi
  have hcenter := weighted_centered_score_integral_bound
    (volume.restrict (Icc 0 g.initial.Ly)) (volume.restrict (Icc 0 g.initial.Lx))
    (fun z => L.density (t,z)) (fun z => S.actualPriceWeight L (t,z))
    (fun z => σ z-m z.1) rExp (by linarith) hr2 hp0 hW hE.1 hM
  have hqc : Continuous (fun x => g.q (t,x)) := g.continuous_q.comp (continuous_const.prodMk continuous_id)
  have hqxc : Continuous (fun x => g.qx (t,x)) := g.continuous_qx.comp (continuous_const.prodMk continuous_id)
  have hS : IntegrableOn (fun x => g.q (t,x)*|g.qx (t,x)/g.q (t,x)|^rExp)
      (Icc 0 g.initial.Lx) :=
    (hqc.mul ((hqxc.div hqc (fun x => (g.positive_q t ⟨ht.1.le,ht.2⟩ x).ne')).abs.rpow_const
      (fun _ => Or.inr (by linarith)))).integrableOn_Icc
  have hraw := centered_raw_score_integral_bound
    (volume.restrict (Icc 0 g.initial.Ly)) (volume.restrict (Icc 0 g.initial.Lx))
    (fun z => L.density (t,z)) σ (fun x => g.q (t,x)) (fun x => g.qx (t,x)/g.q (t,x))
    m rExp hr.le hp hp0 (ae_of_all _ (g.positive_q t ⟨ht.1.le,ht.2⟩))
    hmass hσp hσmean hσr hcenter.1 hS
  have hCbound : (∫ z,|σ z-m z.1|^rExp*L.density (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤
      (r.timeEnergy t/amin)^(rExp/2)*(S.priceRootInverseMoment L rExp t)^(1-rExp/2) := by
    apply hcenter.2.trans
    apply mul_le_mul_of_nonneg_right
    · apply Real.rpow_le_rpow _ hE.2 (by linarith)
      exact integral_nonneg_of_ae ((hp0.and hW).mono (fun z hz => by
        exact mul_nonneg (mul_nonneg hz.1 hz.2.le) (sq_nonneg _)))
    · exact Real.rpow_nonneg (integral_nonneg_of_ae ((hp0.and hW).mono (fun z hz =>
        mul_nonneg hz.1 (Real.rpow_nonneg hz.2.le _)))) _
  have hrootEq : (fun z => |rootGradient (1/rExp) (L.density (t,z)) (D (t,z))|^rExp)=ᵐ[
      rectangleMeasure g.initial.Lx g.initial.Ly]
      (fun z => (1/rExp)^rExp*(|σ z|^rExp*L.density (t,z))) := by
    filter_upwards [hp0] with z hpz
    rw [rootGradient_power_identity rExp _ _ _ hr hpz (hDscore z)]
    ring
  refine ⟨(hσr.const_mul ((1/rExp)^rExp)).congr hrootEq.symm,?_⟩
  rw [integral_congr_ae hrootEq,integral_const_mul]
  have hAdd : S.scalarScorePowerMoment rExp t+
      2*(∫ z,|σ z-m z.1|^rExp*L.density (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤
      S.scalarScorePowerMoment rExp t+
        2*((r.timeEnergy t/amin)^(rExp/2)*(S.priceRootInverseMoment L rExp t)^(1-rExp/2)) := by
    linarith only [hCbound]
  have hh := hraw.trans (mul_le_mul_of_nonneg_left hAdd
    (show 0≤(3:ℝ)^rExp by positivity))
  have hh' := mul_le_mul_of_nonneg_left hh (show 0≤(1/rExp)^rExp by positivity)
  simpa only [scalarScorePowerMoment,rectangleMeasure,mul_assoc] using hh'

/-- A single raw price derivative, constructed before choosing the exponent,
satisfies all weak root identities and all quantitative estimates. The raw
fixed-torus Fisher budget is discharged by the finite construction. -/
theorem actual_weak_price_roots_with_estimates (hg : g.SmoothFactorTimeProfile)
    (amin : ℝ) (hmin : 0<amin) (ha : ∀ t∈Icc 0 g.T,∀ x,amin≤g.a (t,x)) :
    ∃ D : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0) ∧
      (∀ w,L.density w=0 → D w=0) ∧
      (∀ rExp : ℝ,1<rExp → rExp<2 →
        MemLp (fun w => (L.density w)^(1/rExp)) (ENNReal.ofReal rExp)
          (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
        MemLp (fun w => rootGradient (1/rExp) (L.density w) (D w))
          (ENNReal.ofReal rExp) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
        HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
          (fun w => (L.density w)^(1/rExp))
          (fun w => rootGradient (1/rExp) (L.density w) (D w)) (1,0) ∧
        (∀ᵐ t ∂activeTimeMeasure g.T,
          Integrable (fun z => |rootGradient (1/rExp) (L.density (t,z)) (D (t,z))|^rExp)
            (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
          (∫ z,|rootGradient (1/rExp) (L.density (t,z)) (D (t,z))|^rExp
            ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤
            (1/rExp)^rExp*(3:ℝ)^rExp*(S.scalarScorePowerMoment rExp t+
              2*(r.timeEnergy t/amin)^(rExp/2)*(S.priceRootInverseMoment L rExp t)^(1-rExp/2)))) := by
  obtain ⟨D,hw,hz,hD2,hroots⟩ := S.actual_raw_price_derivative_and_roots L
  refine ⟨D,hw,hz,?_⟩
  intro rExp hr hr2
  exact ⟨(r.actual_weak_factor_root hg rExp hr hr2).1,(hroots rExp hr hr2).1,
    (hroots rExp hr hr2).2,r.actual_weak_price_root_slice_estimate hg D hw hz hD2 rExp hr hr2 amin hmin ha⟩

end DissipationRepresentative
end ClassicalSelectedFiniteDensitySequence
end
end LSV
