import LSV.WeakTorusRootChain

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A scalar weak derivative with the actual periodic trace encoded by all
smooth endpoint-matching tests. Integrability is part of the predicate. -/
def HasPeriodicIntervalWeakDerivative (L : ℝ) (p D : ℝ → ℝ) : Prop :=
  IntegrableOn p (Icc 0 L) ∧ IntegrableOn D (Icc 0 L) ∧
    ∀ G : ℝ → ℝ,ContDiff ℝ ∞ G → G L=G 0 →
      (∫ y in Icc 0 L,D y*G y)=-(∫ y in Icc 0 L,p y*deriv G y)

/-- The periodic weak formula and its L1 requirements are consequences of
an AC representative and its genuine a.e. derivative. -/
theorem periodic_interval_weak_of_ac (L : ℝ) (hL : 0<L) (p D P : ℝ → ℝ)
    (he : p =ᵐ[volume.restrict (Icc 0 L)] P)
    (hP : AbsolutelyContinuousOnInterval P 0 L) (htrace : P L=P 0)
    (hd : ∀ᵐ y ∂volume.restrict (Icc 0 L),HasDerivAt P (D y) y) :
    HasPeriodicIntervalWeakDerivative L p D := by
  have hc : ContinuousOn P (Icc 0 L) := by simpa only [uIcc_of_le hL.le] using hP.continuousOn
  have hpi : IntegrableOn p (Icc 0 L) :=
    (hc.integrableOn_compact isCompact_Icc).congr he.symm
  have hDi : IntegrableOn D (Icc 0 L) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp hP.intervalIntegrable_deriv).congr
      (hd.mono (fun y hy => hy.deriv))
  refine ⟨hpi,hDi,?_⟩
  intro G hG hper
  have hGa : AbsolutelyContinuousOnInterval G 0 L :=
    (hG.of_le (by simp : (1:ℕ∞)≤∞)).contDiffOn.absolutelyContinuousOnInterval
  have hi := hP.integral_mul_deriv_eq_deriv_mul hGa
  rw [htrace,hper,sub_self,zero_sub,intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_of_le hL.le,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc] at hi
  have he0 : (∫ y in Icc 0 L,P y*deriv G y)=∫ y in Icc 0 L,p y*deriv G y :=
    integral_congr_ae (he.mono (fun y hy => by dsimp; rw [hy]))
  have he1 : (∫ y in Icc 0 L,deriv P y*G y)=∫ y in Icc 0 L,D y*G y :=
    integral_congr_ae (hd.mono (fun y hy => by dsimp; rw [hy.deriv]))
  rw [he0,he1] at hi
  linarith

/-- Conversely, the AC representative is constructed from the distributional
formula; it is never an extra smoothness premise. -/
theorem HasPeriodicIntervalWeakDerivative.ac_representative
    {L : ℝ} {p D : ℝ → ℝ} (h : HasPeriodicIntervalWeakDerivative L p D) (hL : 0<L) :
    ∃ P : ℝ → ℝ,p =ᵐ[volume.restrict (Icc 0 L)] P ∧
      AbsolutelyContinuousOnInterval P 0 L ∧ P L=P 0 ∧
      (∀ᵐ y ∂volume.restrict (Icc 0 L),HasDerivAt P (D y) y) := by
  apply weak_periodic_interval_ac_representative p D L hL h.1 h.2.1
  · intro φ hs
    have h0 : φ 0=0 := image_eq_zero_of_notMem_tsupport (fun hz => (hs hz).1.false)
    have hL0 : φ L=0 := image_eq_zero_of_notMem_tsupport (fun hz => (lt_irrefl L) (hs hz).2)
    have he := h.2.2 (φ : ℝ → ℝ) φ.property.1 (by rw [hL0,h0])
    have hs0 : Function.support (φ : ℝ → ℝ)⊆Icc 0 L :=
      (subset_closure.trans hs).trans Ioo_subset_Icc_self
    have hs1 : Function.support (deriv (φ : ℝ → ℝ))⊆Icc 0 L :=
      (support_deriv_subset.trans hs).trans Ioo_subset_Icc_self
    have he0 (F G : ℝ → ℝ) (hG : Function.support G⊆Icc 0 L) :
        (∫ y in Icc 0 L,F y*G y)=∫ y,F y*G y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [Function.notMem_support.mp (fun hz => hy (hG hz)),mul_zero])
    rw [he0 D φ hs0,he0 p (deriv (φ : ℝ → ℝ)) hs1] at he
    exact he.symm
  · have he := h.2.2 (fun _ => 1) contDiff_const rfl
    simpa only [mul_one,deriv_const,mul_zero,integral_zero,neg_zero] using he

/-- Product rule for weak periodic densities. Product integrability and the
product derivative are both derived from their AC representatives. -/
theorem HasPeriodicIntervalWeakDerivative.mul
    {L : ℝ} {p D q E : ℝ → ℝ}
    (hp : HasPeriodicIntervalWeakDerivative L p D)
    (hq : HasPeriodicIntervalWeakDerivative L q E) (hL : 0<L) :
    HasPeriodicIntervalWeakDerivative L (fun y => p y*q y)
      (fun y => D y*q y+p y*E y) := by
  obtain ⟨P,hpP,hP,hPt,hPD⟩ := hp.ac_representative hL
  obtain ⟨Q,hqQ,hQ,hQt,hQE⟩ := hq.ac_representative hL
  apply periodic_interval_weak_of_ac L hL _ _ (fun y => P y*Q y)
    (hpP.mul hqQ) (hP.fun_mul hQ) (by rw [hPt,hQt])
  filter_upwards [hpP,hqQ,hPD,hQE] with y hpy hqy hdy hey
  simpa only [Pi.mul_def,hpy,hqy] using hdy.mul hey

/-- Reciprocal composition is AC on a range bounded away from zero. The
range upper bound is supplied by continuity on the compact interval. -/
theorem positive_interval_ac_inv (Q : ℝ → ℝ) (L c : ℝ) (hL : 0<L) (hc : 0<c)
    (hQ : AbsolutelyContinuousOnInterval Q 0 L) (hb : ∀ y∈Icc 0 L,c≤Q y) :
    AbsolutelyContinuousOnInterval (fun y => (Q y)⁻¹) 0 L := by
  have hcont : ContinuousOn Q (Icc 0 L) := by simpa only [uIcc_of_le hL.le] using hQ.continuousOn
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hcont
  have hmap : MapsTo Q (uIcc 0 L) (Icc c M) := by
    intro y hy
    rw [uIcc_of_le hL.le] at hy
    exact ⟨hb y hy,hM (mem_image_of_mem Q hy)⟩
  have hF : ContDiffOn ℝ 1 (fun z : ℝ => z⁻¹) (Icc c M) :=
    contDiffOn_id.inv (fun z hz => (hc.trans_le hz.1).ne')
  obtain ⟨K,hK⟩ := hF.exists_lipschitzOnWith (by norm_num) (convex_Icc c M) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval hmap hQ

/-- Weak quotient rule with only a positive lower bound on the denominator
on this fixed interval. Both the weak derivative and its integrability follow;
no differentiability of the density or conditional moment is assumed. -/
theorem HasPeriodicIntervalWeakDerivative.div
    {L : ℝ} {p D q E : ℝ → ℝ}
    (hp : HasPeriodicIntervalWeakDerivative L p D)
    (hq : HasPeriodicIntervalWeakDerivative L q E) (hL : 0<L)
    (c : ℝ) (hc : 0<c) (hqc : ∀ᵐ y ∂volume.restrict (Icc 0 L),c≤q y) :
    HasPeriodicIntervalWeakDerivative L (fun y => p y/q y)
      (fun y => (D y*q y-p y*E y)/(q y)^2) := by
  obtain ⟨P,hpP,hP,hPt,hPD⟩ := hp.ac_representative hL
  obtain ⟨Q,hqQ,hQ,hQt,hQE⟩ := hq.ac_representative hL
  have hQc : ∀ y∈Icc 0 L,c≤Q y := by
    have hcont : ContinuousOn (fun y => Q y-c) (Icc 0 L) :=
      (show ContinuousOn Q (Icc 0 L) by simpa only [uIcc_of_le hL.le] using hQ.continuousOn).sub continuousOn_const
    have hh := continuous_interval_nonnegative_of_ae (fun y => Q y-c) L hL hcont (by
      filter_upwards [hqQ,hqc] with y he hb
      linarith)
    intro y hy
    linarith [hh y hy]
  have hAC : AbsolutelyContinuousOnInterval (fun y => P y/Q y) 0 L := by
    simpa only [div_eq_mul_inv] using hP.fun_mul (positive_interval_ac_inv Q L c hL hc hQ hQc)
  apply periodic_interval_weak_of_ac L hL _ _ (fun y => P y/Q y)
    (hpP.div hqQ) hAC (by rw [hPt,hQt])
  filter_upwards [hpP,hqQ,hPD,hQE,ae_restrict_mem measurableSet_Icc] with y hpy hqy hdy hey hym
  simpa only [Pi.div_def,hpy,hqy] using hdy.div hey (hc.trans_le (hQc y hym)).ne'

end
end LSV
