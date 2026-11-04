import LSV.RootTimeBudgets
import LSV.Classical.ActualWeakPriceRootEstimate
import LSV.Classical.ActualWeakCoercivityEntry

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Time integration of the actual factor root, retaining the exact moment
eta^(-2 beta) and the actual total dissipation. -/
theorem actual_weak_factor_root_time_estimate (hg : g.SmoothFactorTimeProfile)
    (rExp : ℝ) (hr : 1<rExp) (hr2 : rExp<2)
    (δ Q B : ℝ) (hδ : 0<δ) (hδT : δ<g.T) (hQ : 0≤Q)
    (hM : ∀ᵐ t ∂activeTimeMeasure g.T,0≤r.factorRootInverseMoment rExp t ∧
      r.factorRootInverseMoment rExp t≤Q)
    (hB : (∫ t in δ..g.T,r.timeEnergy t)≤B) :
    (∫ t in δ..g.T,∫ z,|r.factorRootDerivative rExp (t,z)|^rExp
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤
      (1/rExp)^rExp*Q^(1-rExp/2)*(g.T-δ+B) := by
  have hsub : Ioc δ g.T⊆Ioc 0 g.T := fun t ht=>⟨hδ.trans ht.1,ht.2⟩
  have hGp := integrable_abs_rpow_of_memLp (by linarith : 0<rExp)
    (r.actual_weak_factor_root hg rExp hr hr2).2.1
  have hGi : IntegrableOn (fun t=>∫ z,|r.factorRootDerivative rExp (t,z)|^rExp
      ∂rectangleMeasure g.initial.Lx g.initial.Ly) (Ioc δ g.T) :=
    hGp.integral_prod_left.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hEi : IntegrableOn r.timeEnergy (Ioc δ g.T) := r.timeEnergy_integrable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hmass : (volume.restrict (Ioc δ g.T)).real univ=g.T-δ := by
    simp [Measure.real,Real.volume_Ioc,hδT.le]
  have hb := integral_root_score_budget (volume.restrict (Ioc δ g.T))
    (fun t=>∫ z,|r.factorRootDerivative rExp (t,z)|^rExp
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)
    r.timeEnergy (r.factorRootInverseMoment rExp) (fun _=>0)
    ((1/rExp)^rExp) 1 1 Q 0 B (rExp/2) (by positivity) (by norm_num) (by norm_num)
    hQ (by linarith) (by linarith) hGi hEi
    (ae_restrict_of_ae_restrict_of_subset hsub (r.timeEnergy_nonnegative hg))
    (ae_restrict_of_ae_restrict_of_subset hsub hM) (ae_of_all _ (fun _=>le_rfl))
    (by simpa only [intervalIntegral.integral_of_le hδT.le] using hB)
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (r.actual_weak_factor_root_total_estimate hg rExp hr hr2)] with t ht
      simpa only [div_one,one_mul,zero_add,mul_assoc] using ht)
  simpa only [intervalIntegral.integral_of_le hδT.le,hmass,zero_mul,one_mul,zero_add,div_one,mul_assoc] using hb

/-- Time integration in the price direction. The raw weak derivative was
constructed before quotient differentiation; no new differentiability or
coercivity of the limit density is introduced here. -/
theorem actual_weak_price_root_time_estimate (hg : g.SmoothFactorTimeProfile)
    (D : ℝ × (ℝ × ℝ)→ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hz : ∀ w,L.density w=0→D w=0)
    (hD2 : Integrable (fun w=>(D w)^2/L.density w) (activeRectMeasure g.T g.initial.Lx g.initial.Ly))
    (rExp : ℝ) (hr : 1<rExp) (hr2 : rExp<2)
    (amin : ℝ) (hmin : 0<amin) (ha : ∀ t∈Icc 0 g.T,∀ x,amin≤g.a (t,x))
    (δ Q J B : ℝ) (hδ : 0<δ) (hδT : δ<g.T) (hQ : 0≤Q)
    (hM : ∀ᵐ t ∂activeTimeMeasure g.T,0≤S.priceRootInverseMoment L rExp t ∧
      S.priceRootInverseMoment L rExp t≤Q)
    (hJ : ∀ t∈Ioc δ g.T,S.scalarScorePowerMoment rExp t≤J)
    (hB : (∫ t in δ..g.T,r.timeEnergy t)≤B) :
    (∫ t in δ..g.T,∫ z,|rootGradient (1/rExp) (L.density (t,z)) (D (t,z))|^rExp
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤
      (1/rExp)^rExp*(3:ℝ)^rExp*(J*(g.T-δ)+2*Q^(1-rExp/2)*(g.T-δ+B/amin)) := by
  have hsub : Ioc δ g.T⊆Ioc 0 g.T := fun t ht=>⟨hδ.trans ht.1,ht.2⟩
  have hGp := (weighted_rootGradient_integral_estimate L.density D (fun _=>1)
    rExp hr hr2 (S.actual_density_active_rect_L1 L).2.1
    (ae_of_all _ (fun _=>by norm_num)) (ae_of_all _ hz)
    (by simpa only [one_mul] using hD2)
    (by simpa only [Real.one_rpow,mul_one] using hw.1)).1
  have hGi : IntegrableOn (fun t=>∫ z,|rootGradient (1/rExp) (L.density (t,z)) (D (t,z))|^rExp
      ∂rectangleMeasure g.initial.Lx g.initial.Ly) (Ioc δ g.T) :=
    hGp.integral_prod_left.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hEi : IntegrableOn r.timeEnergy (Ioc δ g.T) := r.timeEnergy_integrable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hmass : (volume.restrict (Ioc δ g.T)).real univ=g.T-δ := by
    simp [Measure.real,Real.volume_Ioc,hδT.le]
  have hb := integral_root_score_budget (volume.restrict (Ioc δ g.T))
    (fun t=>∫ z,|rootGradient (1/rExp) (L.density (t,z)) (D (t,z))|^rExp
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)
    r.timeEnergy (S.priceRootInverseMoment L rExp) (S.scalarScorePowerMoment rExp)
    ((1/rExp)^rExp*(3:ℝ)^rExp) 2 amin Q J B (rExp/2) (by positivity) (by norm_num) hmin
    hQ (by linarith) (by linarith) hGi hEi
    (ae_restrict_of_ae_restrict_of_subset hsub (r.timeEnergy_nonnegative hg))
    (ae_restrict_of_ae_restrict_of_subset hsub hM)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hJ t ht)
    (by simpa only [intervalIntegral.integral_of_le hδT.le] using hB)
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (r.actual_weak_price_root_slice_estimate hg D hw hz hD2 rExp hr hr2 amin hmin ha)] with t ht
      exact ht.2)
  simpa only [intervalIntegral.integral_of_le hδT.le,hmass] using hb

end ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
end
end LSV
