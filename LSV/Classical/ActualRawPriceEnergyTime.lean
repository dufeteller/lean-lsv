import LSV.Classical.ActualRawPriceWeightMoment
import LSV.Classical.CenteredPriceWeakTests
import LSV.Classical.CenteredFactorEnergy

open MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem rawPricePerspectiveWeight_measurable (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) : Measurable (S.rawPricePerspectiveWeight L) := by
  have h:=(Lp.stronglyMeasurable L.density).measurable.mul (S.rawPricePerspectiveMultiplier_measurable hg L)
  convert h using 1
  ext w;dsimp [rawPricePerspectiveWeight,rawPricePerspectiveMultiplier];ring

/-- Positivity and the zero-set implication for the genuine raw derivative.
They hold on the actual occupation measure, not on artificially completed
conditional fields outside the full-measure set. -/
theorem rawPricePerspectiveWeight_nonnegative_zero (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (D : ℝ×(ℝ×ℝ)→ℝ)
    (hz : ∀ w,L.density w=0 → D w=0) :
    ∀ᵐ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly,
      0≤S.rawPricePerspectiveWeight L w ∧ (S.rawPricePerspectiveWeight L w=0 → D w=0) := by
  have hbudget:=S.actual_timewise_conditional_budgets hg L 1 2 2 (by norm_num)
    (by norm_num [Real.holderConjugate_iff])
  have hcoord : Measurable (fun w:(ℝ×ℝ)×ℝ=>(w.1.1,(w.1.2,w.2))):=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hi : Measurable (S.limitSourceMoment L (fun w=>(g.timeV w)⁻¹)):=
    (((hg.V.continuous.measurable.inv.mul (Lp.stronglyMeasurable L.density).measurable).comp hcoord).stronglyMeasurable.integral_prod_right').measurable.div g.continuous_q.measurable
  have hKm : Measurable (S.limitEntropyKField L):=
    ((S.limitConditionalMoment_measurable hg L).mul hi).sub measurable_const
  have hK : ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx,0≤S.limitEntropyKField L tx :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hKm)).mpr
      (hbudget.mono (fun _ ht=>ht.2.2.2.2.1))
  have hM:=S.limit_conditional_moment_positive hg L.index L.strict_index L.density L.strong L.nonnegative L.support
  have htx : Measure.QuasiMeasurePreserving (fun w : ℝ×(ℝ×ℝ)=>(w.1,w.2.1))
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) (activePriceMeasure g.T g.initial.Lx) :=
    Measure.quasiMeasurePreserving_fst.comp
      ((measurePreserving_prodAssoc (activeTimeMeasure g.T) (volume.restrict (Icc 0 g.initial.Lx))
        (volume.restrict (Icc 0 g.initial.Ly))).symm.quasiMeasurePreserving)
  filter_upwards [(S.actual_density_active_rect_L1 L).2.1,htx.ae hK,htx.ae hM] with w hp hK hM
  have hH : 0<1+S.limitEntropyKField L (w.1,w.2.1):=by linarith
  have hW : 0<S.actualPriceWeight L w:=div_pos ((g.coeff w.1).pV w.2) hM
  refine ⟨div_nonneg (mul_nonneg hp hH.le) hW.le,?_⟩
  intro hc
  have hpz : L.density w=0:=by
    have hm : L.density w*(1+S.limitEntropyKField L (w.1,w.2.1))=0:=
      (div_eq_zero_iff.mp hc).resolve_right hW.ne'
    exact (mul_eq_zero.mp hm).resolve_right hH.ne'
  exact hz w hpz

namespace DissipationRepresentative
variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Time-integrated raw price perspective budget. The score bound J is
explicit and will be discharged by the constructed scalar curve. -/
theorem actual_raw_price_energy_time (hg : g.SmoothFactorTimeProfile)
    (D : ℝ×(ℝ×ℝ)→ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0))
    (hz : ∀ w,L.density w=0 → D w=0)
    (amin : ℝ) (hmin : 0<amin) (ha : ∀ t∈Icc 0 g.T,∀ x,amin≤g.a (t,x))
    (δ J : ℝ) (hδ : 0<δ) (hδT : δ<g.T)
    (hscore : ∀ t∈Ioc δ g.T,S.scalarScorePowerMoment 2 t≤J) :
    let κ:=volume.restrict (Icc δ g.T)
    let ν:=rectangleMeasure g.initial.Lx g.initial.Ly
    Integrable (fun w=>(D w)^2/S.rawPricePerspectiveWeight L w) (κ.prod ν) ∧
      (∫ w,(D w)^2/S.rawPricePerspectiveWeight L w ∂κ.prod ν)≤
        2/amin*(∫ t in δ..g.T,r.timeEnergy t)+2*J*(g.T-δ) := by
  intro κ ν
  have hsub : Icc δ g.T⊆Ioc 0 g.T:=fun t ht=>⟨hδ.trans_le ht.1,ht.2⟩
  have hκ : κ≤activeTimeMeasure g.T:=Measure.restrict_mono hsub le_rfl
  have hle : κ.prod ν≤activeRectMeasure g.T g.initial.Lx g.initial.Ly:=Measure.prod_mono hκ le_rfl
  let E:=fun w=>(D w)^2/S.rawPricePerspectiveWeight L w
  have hEi : Integrable r.timeEnergy κ:=r.timeEnergy_integrable.mono_measure hκ
  have hscoreae : ∀ᵐ t ∂κ,S.scalarScorePowerMoment 2 t≤J:=by
    have he : κ=volume.restrict (Ioc δ g.T):=
      Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume:Measure ℝ))).symm
    rw [he]
    exact (ae_restrict_mem measurableSet_Ioc).mono (fun t ht=>hscore t ht)
  have hf : ∀ᵐ t ∂κ,Integrable (fun z=>E (t,z)) ν ∧
      (∫ z,E (t,z) ∂ν)≤2/amin*r.timeEnergy t+2*J:=by
    filter_upwards [(r.actual_raw_price_perspective_slice hg D hw hz amin hmin ha).filter_mono (ae_mono hκ),hscoreae]
      with t ht hs
    refine ⟨ht.1,ht.2.trans ?_⟩
    have he : 2*(r.timeEnergy t/amin)=2/amin*r.timeEnergy t:=by ring
    rw [he]
    linarith only [hs]
  have hEm : AEStronglyMeasurable E (κ.prod ν):=
    ae_real_div ((hw.2.1.mono_measure hle).aestronglyMeasurable.pow 2)
      (S.rawPricePerspectiveWeight_measurable hg L).aestronglyMeasurable
  have hE0 : ∀ᵐ w ∂κ.prod ν,0≤E w:=
    ((S.rawPricePerspectiveWeight_nonnegative_zero hg L D hz).filter_mono (ae_mono hle)).mono
      (fun w hw=>div_nonneg (sq_nonneg _) hw.1)
  obtain ⟨hi,hb⟩:=integrable_nonnegative_prod_of_fibre_bound κ ν E _ hEm hE0
    ((hEi.const_mul (2/amin)).add (integrable_const (2*J))) hf
  refine ⟨hi,?_⟩
  have hmass : κ.real univ=g.T-δ:=by simp [κ,Measure.real,Real.volume_Icc,hδT.le]
  have he : κ=volume.restrict (Ioc δ g.T):=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume:Measure ℝ))).symm
  simp only [Pi.add_apply] at hb
  rw [integral_add (hEi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,hmass,smul_eq_mul] at hb
  simpa only [E,he,intervalIntegral.integral_of_le hδT.le,mul_comm] using hb

end DissipationRepresentative
end ClassicalSelectedFiniteDensitySequence
end
end LSV
