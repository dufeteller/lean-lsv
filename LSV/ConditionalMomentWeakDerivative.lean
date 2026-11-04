import LSV.ScalarWeakBridge
import LSV.WeakConditionalScoreCentering

open MeasureTheory Filter Set
namespace LSV
noncomputable section

def varianceMoment (p V : (ℝ × ℝ) → ℝ) (x : ℝ) : ℝ := ∫ y, V (x,y)*p (x,y)
def varianceMomentDerivative (p D V Vx : (ℝ × ℝ) → ℝ) (x : ℝ) : ℝ :=
  ∫ y, Vx (x,y)*p (x,y)+V (x,y)*D (x,y)
def actualConditionalMoment (p V : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  varianceMoment p V x/q x
def actualCenteredMean (p D V : (ℝ × ℝ) → ℝ) (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y, V (x,y)*D (x,y))/varianceMoment p V x-S x
def actualVarianceLogMean (p V Vx : (ℝ × ℝ) → ℝ) (x : ℝ) : ℝ :=
  (∫ y, Vx (x,y)*p (x,y))/varianceMoment p V x

theorem positive_variance_fiber_moment_ae
    (p V : ℝ → ℝ) (hp0 : ∀ᵐ y ∂volume, 0 ≤ p y) (hV : ∀ᵐ y ∂volume, 0 < V y)
    (hVp : Integrable (fun y => V y*p y) volume) (hm : 0 < ∫ y, p y) :
    0 < ∫ y, V y*p y := by
  have h0 : ∀ᵐ y ∂volume, 0 ≤ V y*p y := by
    filter_upwards [hp0,hV] with y hy hv
    exact mul_nonneg hv.le hy
  have hn := integral_nonneg_of_ae h0
  apply lt_of_le_of_ne hn
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae h0 hVp).mp he.symm
  have hpz : p =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [hz,hV] with y hy hv
    exact (mul_eq_zero.mp hy).resolve_left (ne_of_gt hv)
  have hmass : (∫ y, p y)=0 := by rw [integral_congr_ae hpz]; simp
  linarith

theorem actual_conditional_moment_positive
    (p V : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ) (hp : Integrable p volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hV : ∀ᵐ z ∂volume, 0 < V z)
    (hVp : Integrable (fun z => V z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q) (hq : ∀ᵐ x ∂volume, 0 < q x) :
    ∀ᵐ x ∂volume, 0 < actualConditionalMoment p V q x := by
  filter_upwards [hm,hq,hVp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
    Measure.ae_ae_of_ae_prod hV] with x hx hqx hVpi hp0x hVx
  have hmass : 0 < ∫ y, p (x,y) := by
    change (∫ y, p (x,y))=q x at hx
    rw [hx]; exact hqx
  exact div_pos (positive_variance_fiber_moment_ae _ _ hp0x hVx hVpi hmass) hqx

/-- The weak derivative of the unnormalized conditional moment is obtained
from the weak product rule and Fubini. V need NOT be globally integrable. -/
theorem variance_moment_weak_derivative
    (p D V Vx : (ℝ × ℝ) → ℝ)
    (hp : HasWeakDirectionalDerivative p D (1,0)) (hV : HasWeakDirectionalDerivative V Vx (1,0))
    (hVp : Integrable (fun z => V z*p z) volume)
    (hVD : Integrable (fun z => V z*D z) volume)
    (hVxp : Integrable (fun z => Vx z*p z) volume) :
    HasWeakScalarDerivative (varianceMoment p V) (varianceMomentDerivative p D V Vx) := by
  have hweak := local_weak_product V Vx p D (1,0) hV hp
    hVp.locallyIntegrable hVD.locallyIntegrable hVxp.locallyIntegrable
  have hN : Integrable (fun z => Vx z*p z+V z*D z) volume := hVxp.add hVD
  refine ⟨hVp.integral_prod_left.locallyIntegrable,hN.integral_prod_left.locallyIntegrable,?_⟩
  exact weak_marginal_derivative _ _ hVp hN hweak.2.2

/-- Congruence of the DERIVED scalar weak derivative under an a.e. equality.
The new formula is not supplied as an independent distributional premise. -/
theorem scalar_weak_derivative_congr
    (f D E : ℝ → ℝ) (hw : HasWeakScalarDerivative f D) (he : D =ᵐ[volume] E) :
    HasWeakScalarDerivative f E := by
  refine ⟨hw.1,hw.2.1.congr he,?_⟩
  intro β
  rw [← hw.2.2 β]
  exact integral_congr_ae (he.symm.mono (fun x hx => congrArg (fun a : ℝ => a*β x) hx))

set_option maxHeartbeats 1000000 in
/-- The ORIGINAL conditional moment M=(integral Vp)/q has the derived weak
scalar derivative M(m+n), with m,n defined from actual integrals. No weak
M derivative or M_x=M(m+n) identity is a premise. Weighted q-quotient local
integrabilities are explicit estimates still to be packaged from scalar
bounds and moments in the full existence construction. -/
theorem actual_conditional_moment_weak_derivative
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ)
    (hpi : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hV0 : ∀ᵐ z ∂volume, 0 < V z)
    (hp : HasWeakDirectionalDerivative p D (1,0)) (hV : HasWeakDirectionalDerivative V Vx (1,0))
    (hVp : Integrable (fun z => V z*p z) volume)
    (hVD : Integrable (fun z => V z*D z) volume)
    (hVxp : Integrable (fun z => Vx z*p z) volume)
    (hm : (fun x => ∫ y, p (x,y)) =ᵐ[volume] q) (hq : ∀ᵐ x ∂volume, 0 < q x)
    (hqs : HasWeakScalarDerivative q (fun x => q x*S x))
    (hiq : LocallyIntegrable (fun x => (q x)⁻¹) volume)
    (hQiq : LocallyIntegrable (fun x => (q x*S x)/(q x)^2) volume)
    (hMq : LocallyIntegrable (actualConditionalMoment p V q) volume)
    (hAMq : LocallyIntegrable (fun x => varianceMomentDerivative p D V Vx x/q x) volume)
    (hAQq : LocallyIntegrable (fun x => varianceMoment p V x*(q x*S x)/(q x)^2) volume) :
    HasWeakScalarDerivative (actualConditionalMoment p V q)
      (fun x => actualConditionalMoment p V q x*
        (actualCenteredMean p D V S x+actualVarianceLogMean p V Vx x)) := by
  have hA := variance_moment_weak_derivative p D V Vx hp hV hVp hVD hVxp
  have hM := scalar_local_weak_quotient (varianceMoment p V) (varianceMomentDerivative p D V Vx)
    q (fun x => q x*S x) hA hqs (hq.mono (fun x hx => ne_of_gt hx)) hiq hQiq hMq hAMq hAQq
  have hMpos := actual_conditional_moment_positive p V q hpi hp0 hV0 hVp hm hq
  apply scalar_weak_derivative_congr _ _ _ hM
  filter_upwards [hq,hMpos,hVD.prod_right_ae,hVxp.prod_right_ae] with x hqx hMx hVDx hVxx
  have hqn : q x ≠ 0 := ne_of_gt hqx
  have hAn : varianceMoment p V x ≠ 0 := by
    intro h0
    simp only [actualConditionalMoment,h0,zero_div] at hMx
    linarith
  have hsum : varianceMomentDerivative p D V Vx x =
      (∫ y, Vx (x,y)*p (x,y))+(∫ y, V (x,y)*D (x,y)) := integral_add hVxx hVDx
  change varianceMomentDerivative p D V Vx x/q x-varianceMoment p V x*(q x*S x)/(q x)^2 = _
  rw [hsum]
  dsimp [actualConditionalMoment,actualCenteredMean,actualVarianceLogMean]
  field_simp [hqn,hAn]
  <;> ring

/-- The scalar conditional derivative is lifted to the same plane as p,
ready for the verified local flux quotient rule. -/
theorem actual_conditional_moment_weak_lift
    (p D V Vx : (ℝ × ℝ) → ℝ) (q S : ℝ → ℝ)
    (hM : HasWeakScalarDerivative (actualConditionalMoment p V q)
      (fun x => actualConditionalMoment p V q x*
        (actualCenteredMean p D V S x+actualVarianceLogMean p V Vx x))) :
    HasWeakDirectionalDerivative
      (fun z : ℝ × ℝ => actualConditionalMoment p V q z.1)
      (fun z => actualConditionalMoment p V q z.1*
        (actualCenteredMean p D V S z.1+actualVarianceLogMean p V Vx z.1)) (1,0) :=
  scalar_weak_derivative_lift _ _ hM
end
end LSV
