import LSV.Classical.ActualWeakPriceRootEstimate
import LSV.Classical.ActualJMomentBound
import LSV.ConditionalRawScorePerspective
import LSV.NonnegativeProductFibreBound

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Auxiliary inverse Fisher weight for the actual raw price derivative.
Its higher moments are used only in the all-moment G0 branch. -/
def rawPricePerspectiveWeight (L : S.StrongDensityLimit) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  L.density w*(1+S.limitEntropyKField L (w.1,w.2.1))/S.actualPriceWeight L w

namespace DissipationRepresentative
variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Raw price Fisher estimate on the SAME periodic weak density. The
right side contains only true centered dissipation and the scalar score.
No convergence or bound of the scalar score field is assumed here. -/
theorem actual_raw_price_perspective_slice (hg : g.SmoothFactorTimeProfile)
    (D : ℝ×(ℝ×ℝ)→ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hz : ∀ w,L.density w=0 → D w=0)
    (amin : ℝ) (hmin : 0<amin) (ha : ∀ t∈Icc 0 g.T,∀ x,amin≤g.a (t,x)) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      Integrable (fun z=>(D (t,z))^2/S.rawPricePerspectiveWeight L (t,z))
        (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
      (∫ z,(D (t,z))^2/S.rawPricePerspectiveWeight L (t,z)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤
        2*(r.timeEnergy t/amin)+2*S.scalarScorePowerMoment 2 t := by
  have hp0:=(S.actual_density_active_rect_L1 L).2.1
  have hm:=S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have hM:=S.limit_conditional_moment_positive hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  have hbudget:=S.actual_timewise_conditional_budgets hg L 1 2 2 (by norm_num)
    (by norm_num [Real.holderConjugate_iff])
  filter_upwards [hw.1.prod_right_ae,hw.2.1.prod_right_ae,
    Measure.ae_ae_of_ae_prod hp0,Measure.ae_ae_of_ae_prod hm,
    Measure.ae_ae_of_ae_prod hM,S.actual_raw_price_marginal_derivative L D hw,
    r.actual_centered_price_score_energy hg D hw hz amin hmin ha,hbudget,
    ae_restrict_mem measurableSet_Ioc]
    with t hp hD hp0 hm hM hmargin hE hbudget ht
  let μ:=volume.restrict (Icc 0 g.initial.Lx)
  let ν:=volume.restrict (Icc 0 g.initial.Ly)
  let σ:=fun z:ℝ×ℝ=>D (t,z)/L.density (t,z)
  let W:=fun z:ℝ×ℝ=>S.actualPriceWeight L (t,z)
  let H:=fun x:ℝ=>1+S.limitEntropyKField L (t,x)
  let E:=fun z:ℝ×ℝ=>L.density (t,z)*W z*(σ z-S.rawPriceDerivativeMean L D (t,z.1))^2
  let F:=fun z:ℝ×ℝ=>(D (t,z))^2/S.rawPricePerspectiveWeight L (t,z)
  have hDscore (z : ℝ×ℝ) : D (t,z)=L.density (t,z)*σ z:=weak_score_identity _ _ (hz (t,z))
  have hσp : Integrable (fun z=>σ z*L.density (t,z)) (μ.prod ν):=by
    apply hD.congr
    exact ae_of_all _ (fun z=>(hDscore z).trans (mul_comm _ _))
  have hbounded (f : ℝ×ℝ→ℝ) (hf : Continuous f) :
      ∃C,∀ᵐ z ∂μ.prod ν,‖f z‖≤C:=by
    obtain ⟨C,hC⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨C,(rectangleMeasure_ae_mem _ _).mono (fun z hz=>hC z hz)⟩
  have hVc : Continuous (fun z:ℝ×ℝ=>g.timeV (t,z)):=
    (g.coeff t).sV.continuous
  obtain ⟨CV,hCV⟩:=hbounded _ hVc
  obtain ⟨CI,hCI⟩:=hbounded (fun z=>(g.timeV (t,z))⁻¹)
    (hVc.inv₀ (fun z=>((g.coeff t).pV z).ne'))
  have hiVp:=hp.bdd_mul hVc.aestronglyMeasurable hCV
  have hiViP:=hp.bdd_mul (hVc.inv₀ (fun z=>((g.coeff t).pV z).ne')).aestronglyMeasurable hCI
  have hiVD:=hD.bdd_mul hVc.aestronglyMeasurable hCV
  have hH : ∀ᵐ x ∂μ,1≤H x:=by
    filter_upwards [hbudget.2.2.2.2.1] with x hx
    change 1≤1+S.limitEntropyKField L (t,x)
    change 0≤S.limitEntropyKField L (t,x) at hx
    linarith
  have hfm : AEStronglyMeasurable F (μ.prod ν):=by
    have hwm : Measurable W:=
      (hVc.measurable.div ((S.limitConditionalMoment_measurable hg L).comp
        (measurable_const.prodMk measurable_fst)))
    have hHm : Measurable (fun z:ℝ×ℝ=>H z.1):=
      (measurable_const.add (S.limitEntropyKField_slice_measurable hg L t)).comp measurable_fst
    exact ae_real_div (hD.aestronglyMeasurable.pow 2)
      (ae_real_div (hp.aestronglyMeasurable.mul hHm.aestronglyMeasurable) hwm.aestronglyMeasurable)
  have hF0 : ∀ᵐ z ∂μ.prod ν,0≤F z:=by
    filter_upwards [hp0,Measure.quasiMeasurePreserving_fst.ae hH,
      Measure.quasiMeasurePreserving_fst.ae hM] with z hp hH hM
    have hW : 0<W z:=div_pos ((g.coeff t).pV z) hM
    change 0≤(D (t,z))^2/(L.density (t,z)*H z.1/W z)
    positivity
  have hS : Integrable (fun x=>g.q (t,x)*(g.qx (t,x)/g.q (t,x))^2) μ:=by
    have hqc : Continuous (fun x:ℝ=>g.q (t,x)):=g.continuous_q.comp (continuous_const.prodMk continuous_id)
    have hqxc : Continuous (fun x:ℝ=>g.qx (t,x)):=g.continuous_qx.comp (continuous_const.prodMk continuous_id)
    exact (hqc.mul ((hqxc.div hqc (fun x=>(g.positive_q t ⟨ht.1.le,ht.2⟩ x).ne')).pow 2)).integrableOn_Icc
  have hEi : Integrable E (μ.prod ν):=hE.1
  have hEb : (∫ z,E z ∂μ.prod ν)≤r.timeEnergy t/amin:=hE.2
  have hG : Integrable (fun x=>2*(∫ y,E (x,y) ∂ν)+2*g.q (t,x)*(g.qx (t,x)/g.q (t,x))^2) μ:=by
    convert (hE.1.integral_prod_left.const_mul 2).add (hS.const_mul 2) using 1
    ext x;dsimp [E,W,σ,rawCenteredPriceScore];ring
  have hf : ∀ᵐ x ∂μ,Integrable (fun y=>F (x,y)) ν ∧
      (∫ y,F (x,y) ∂ν)≤2*(∫ y,E (x,y) ∂ν)+2*g.q (t,x)*(g.qx (t,x)/g.q (t,x))^2:=by
    filter_upwards [hp.prod_right_ae,hD.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
      hm,hM,hmargin,hσp.prod_right_ae,hiVp.prod_right_ae,hiViP.prod_right_ae,
      hiVD.prod_right_ae,hE.1.prod_right_ae] with x hp hD hp0 hm hM hmargin hσp hiVp hiViP hiVD hE
    let q:=g.q (t,x)
    let M:=g.limitConditionalMoment L.density (t,x)
    have hq : 0<q:=g.positive_q t ⟨ht.1.le,ht.2⟩ x
    have hMA : (∫ y,g.timeV (t,(x,y))*L.density (t,(x,y)) ∂ν)=M*q:=by
      change _=(_/q)*q
      exact (div_mul_cancel₀ _ hq.ne').symm
    have hwp : Integrable (fun y=>W (x,y)*L.density (t,(x,y))) ν:=by
      convert hiVp.div_const M using 1
      ext y;dsimp [W,actualPriceWeight,M];ring
    have hiwp : Integrable (fun y=>(W (x,y))⁻¹*L.density (t,(x,y))) ν:=by
      convert hiViP.const_mul M using 1
      ext y;dsimp [W,actualPriceWeight,M];simp only [inv_div];ring
    have hwσp : Integrable (fun y=>(W (x,y)*σ (x,y))*L.density (t,(x,y))) ν:=by
      apply (hiVD.div_const M).congr
      apply ae_of_all
      intro y
      change g.timeV (t,(x,y))*D (t,(x,y))/M=_
      rw [hDscore (x,y)]
      dsimp [W,actualPriceWeight,M];ring
    have hwpmean : (∫ y,W (x,y)*L.density (t,(x,y)) ∂ν)=q:=by
      calc
        _=(∫ y,g.timeV (t,(x,y))*L.density (t,(x,y)) ∂ν)/M:=by
          rw [←integral_div];congr 1;ext y;dsimp [W,actualPriceWeight,M];ring
        _=q:=by rw [hMA,mul_div_cancel_left₀ q (show M≠0 from hM.ne')]
    have hσmean : (∫ y,σ (x,y)*L.density (t,(x,y)) ∂ν)=q*(g.qx (t,x)/g.q (t,x)):=by
      calc
        _=∫ y,D (t,(x,y)) ∂ν:=by congr 1;ext y;rw [hDscore (x,y),mul_comm]
        _=g.qx (t,x):=hmargin
        _=_:=by
          change g.qx (t,x)=q*(g.qx (t,x)/q)
          rw [mul_div_cancel₀ _ hq.ne']
    have hwm : (∫ y,(W (x,y)*σ (x,y))*L.density (t,(x,y)) ∂ν)/q=
        S.rawPriceDerivativeMean L D (t,x):=by
      have he : (∫ y,(W (x,y)*σ (x,y))*L.density (t,(x,y)) ∂ν)=
          (∫ y,g.timeV (t,(x,y))*D (t,(x,y)) ∂ν)/M:=by
        rw [←integral_div];congr 1;ext y;rw [hDscore (x,y)];dsimp [W,actualPriceWeight,M];ring
      rw [he]
      change _=(∫ y,g.timeV (t,(x,y))*D (t,(x,y)) ∂ν)/
        (∫ y,g.timeV (t,(x,y))*L.density (t,(x,y)) ∂ν)
      rw [hMA];ring
    have hwi : (∫ y,(W (x,y))⁻¹*L.density (t,(x,y)) ∂ν)/q=H x:=by
      have he : (∫ y,(W (x,y))⁻¹*L.density (t,(x,y)) ∂ν)=
          M*(∫ y,(g.timeV (t,(x,y)))⁻¹*L.density (t,(x,y)) ∂ν):=by
        rw [←integral_const_mul];congr 1;ext y;dsimp [W,actualPriceWeight,M];simp only [inv_div];ring
      rw [he]
      change _=1+(M*((∫ y,(g.timeV (t,(x,y)))⁻¹*L.density (t,(x,y)) ∂ν)/q)-1)
      ring
    have he : Integrable (fun y=>(W (x,y)*(σ (x,y)-
        (∫ z,(W (x,z)*σ (x,z))*L.density (t,(x,z)) ∂ν)/q)^2)*L.density (t,(x,y))) ν:=by
      rw [hwm]
      convert hE using 1
      ext y;dsimp [W,σ,rawCenteredPriceScore];ring
    have hh:=conditional_raw_score_perspective ν (fun y=>L.density (t,(x,y)))
      (fun y=>W (x,y)) (fun y=>σ (x,y)) q (g.qx (t,x)/g.q (t,x)) hq hp hp0 hm
      (fun y=>div_pos ((g.coeff t).pV (x,y)) hM) hwp hiwp hσp hwσp hwpmean hσmean he
    dsimp only at hh
    rw [hwi,hwm] at hh
    have hFeq : (fun y=>F (x,y))=(fun y=>(W (x,y)*(σ (x,y))^2/H x)*L.density (t,(x,y))):=by
      ext y
      by_cases hpz : L.density (t,(x,y))=0
      · simp [F,rawPricePerspectiveWeight,hpz,hz _ hpz]
      · dsimp [F,rawPricePerspectiveWeight,σ,H,W]
        field_simp
    rw [hFeq]
    refine ⟨hh.2.1,?_⟩
    have heq : (fun y=>(W (x,y)*(σ (x,y)-S.rawPriceDerivativeMean L D (t,x))^2)*L.density (t,(x,y)))=
        (fun y=>E (x,y)):=by ext y;dsimp [E];ring
    rw [heq] at hh
    exact hh.2.2
  obtain ⟨hi,hb⟩:=integrable_nonnegative_prod_of_fibre_bound μ ν F _ hfm hF0 hG hf
  refine ⟨hi,?_⟩
  have hge : (∫ x,2*(∫ y,E (x,y) ∂ν)+2*g.q (t,x)*(g.qx (t,x)/g.q (t,x))^2 ∂μ)=
      2*(∫ z,E z ∂μ.prod ν)+2*S.scalarScorePowerMoment 2 t:=by
    have heq : (fun x=>2*(∫ y,E (x,y) ∂ν)+2*g.q (t,x)*(g.qx (t,x)/g.q (t,x))^2)=
        (fun x=>2*(∫ y,E (x,y) ∂ν)+2*(g.q (t,x)*(g.qx (t,x)/g.q (t,x))^2)):=by ext x;ring
    rw [heq,integral_add (hEi.integral_prod_left.const_mul 2) (hS.const_mul 2),
      integral_const_mul,integral_const_mul,←integral_prod _ hEi]
    congr 2
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [Real.rpow_two,sq_abs]
  rw [hge] at hb
  exact hb.trans (by nlinarith only [hEb])

end DissipationRepresentative
end ClassicalSelectedFiniteDensitySequence
end
end LSV
