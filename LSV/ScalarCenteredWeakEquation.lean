import LSV.ScalarGlobalCurveCompactness

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarDensity
variable {d : SmoothPeriodicScalarInput} (q : ClassicalPeriodicScalarDensity d)

/-- Extend the centered law constantly past the two time endpoints. -/
def centeredTimeLaw (t : ℝ) : ProbabilityMeasure ℝ :=
  q.centeredLaw (projIcc 0 d.T d.hT.le t) (projIcc 0 d.T d.hT.le t).property

theorem centeredTimeLaw_of_mem (t : ℝ) (ht : t∈Icc 0 d.T) :
    q.centeredTimeLaw t=q.centeredLaw t ht := by
  simp only [centeredTimeLaw,projIcc_of_mem _ ht]

theorem centeredTimeLaw_continuous : Continuous q.centeredTimeLaw :=
  q.centeredLaw_continuous.comp continuous_projIcc

/-- Fubini and the actual density identify the centered space-time pairing. -/
theorem centered_space_time_pairing (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    (∫ tx,q.jet 0 tx*F (tx.1,tx.2-d.L/2) ∂activePriceMeasure d.T d.L)=
      ∫ t in Icc 0 d.T, ∫ x,F (t,x) ∂(q.centeredTimeLaw t : Measure ℝ) := by
  have hcont : Continuous (fun tx : ℝ × ℝ => q.jet 0 tx*F (tx.1,tx.2-d.L/2)) :=
    (q.continuous 0).mul (hF.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))
  have hi : Integrable (fun tx : ℝ × ℝ => q.jet 0 tx*F (tx.1,tx.2-d.L/2))
      ((volume.restrict (Icc 0 d.T)).prod (volume.restrict (Icc 0 d.L))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod ℝ ℝ]
    exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold activePriceMeasure activeTimeMeasure
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))),integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [q.centeredTimeLaw_of_mem t ht]
  exact (q.centeredLaw_integral t ht (fun x => F (t,x))
    (hF.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable).symm

/-- Compact spatial tests satisfy the scalar equation on the whole line
once their support fits strictly inside the centered cell. This is derived
from the actual periodic equation, not assumed as an interface field. -/
theorem centered_compact_weak_equation (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (R : ℝ) (hz : ∀ x,R≤|x|→f x=0) (hR : R<d.L/2)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) (hβ' : Continuous β')
    (hd : ∀ t,HasDerivAt β (β' t) t) (hT : β d.T=0) :
    (∫ t in Icc 0 d.T, β' t*(∫ x,f x ∂(q.centeredTimeLaw t : Measure ℝ)))+
      (∫ t in Icc 0 d.T, β t*(∫ x,d.a (t,x+d.L/2)/2*
        (deriv (deriv f) x-deriv f x) ∂(q.centeredTimeLaw t : Measure ℝ)))+
      β 0*(∫ x,f x ∂(q.centeredTimeLaw 0 : Measure ℝ))=0 := by
  let F := scalarPeriodizedTest d.L f
  let G := fun x => F (x-d.L/2)
  have hF : ContDiff ℝ ∞ F := scalarPeriodizedTest_smooth d.L R d.hL f hf hz
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_id.sub contDiff_const)
  have hp : Function.Periodic G d.L := by
    intro x
    change F (x+d.L-d.L/2)=F (x-d.L/2)
    rw [show x+d.L-d.L/2=(x-d.L/2)+d.L by ring]
    exact scalarPeriodizedTest_periodic d.L f (x-d.L/2)
  have he (x : ℝ) (hx : x∈Icc 0 d.L) :
      G x=f (x-d.L/2) ∧ deriv G x=deriv f (x-d.L/2) ∧
      deriv (deriv G) x=deriv (deriv f) (x-d.L/2) := by
    have hh := scalarPeriodizedTest_eventuallyEq d.L R d.hL hR f hz (x-d.L/2)
      (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    refine ⟨hh.eq_of_nhds,?_,?_⟩
    · change deriv (fun y => F (y-d.L/2)) x=_
      rw [deriv_comp_sub_const]
      exact hh.deriv_eq
    · have hg : deriv G=(fun y => deriv F (y-d.L/2)) :=
        funext (fun y => deriv_comp_sub_const F (d.L/2) y)
      rw [hg,deriv_comp_sub_const]
      exact hh.deriv.deriv_eq
  have hp0 : (∫ x in Icc 0 d.L,d.r x*G x)=
      ∫ x,f x ∂(q.centeredTimeLaw 0 : Measure ℝ) := by
    rw [q.centeredTimeLaw_of_mem 0 ⟨le_rfl,d.hT.le⟩,
      q.centeredLaw_integral 0 ⟨le_rfl,d.hT.le⟩ f hf.continuous.stronglyMeasurable]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only
    rw [q.initial,(he x hx).1]
  have hmem : ∀ᵐ tx ∂activePriceMeasure d.T d.L, tx.2∈Icc 0 d.L := by
    exact (Measure.ae_prod_iff_ae_ae <| by measurability).mpr
      (ae_of_all _ (fun _ => ae_restrict_mem measurableSet_Icc))
  have htpart :
      (∫ tx,q.jet 0 tx*(β' tx.1*G tx.2) ∂activePriceMeasure d.T d.L)=
      ∫ t in Icc 0 d.T, β' t*(∫ x,f x ∂(q.centeredTimeLaw t : Measure ℝ)) := by
    have hc : Continuous (fun tx : ℝ × ℝ => β' tx.1*f tx.2) :=
      (hβ'.comp continuous_fst).mul (hf.continuous.comp continuous_snd)
    have hh := q.centered_space_time_pairing _ hc
    simp_rw [integral_const_mul] at hh
    rw [← hh]
    apply integral_congr_ae
    exact hmem.mono (fun tx hx => by dsimp only; rw [(he tx.2 hx).1])
  have hgpart :
      (∫ tx,q.jet 0 tx*(β tx.1*(d.a tx/2*(deriv (deriv G) tx.2-deriv G tx.2)))
        ∂activePriceMeasure d.T d.L)=
      ∫ t in Icc 0 d.T, β t*(∫ x,d.a (t,x+d.L/2)/2*
        (deriv (deriv f) x-deriv f x) ∂(q.centeredTimeLaw t : Measure ℝ)) := by
    let H := fun tx : ℝ × ℝ => β tx.1*(d.a (tx.1,tx.2+d.L/2)/2*
      (deriv (deriv f) tx.2-deriv f tx.2))
    have hf₁ : ContDiff ℝ ∞ (deriv f) := hf.deriv'
    have hf₂ : ContDiff ℝ ∞ (deriv (deriv f)) := hf₁.deriv'
    have hc : Continuous H := (hβ.continuous.comp continuous_fst).mul
      (((d.smooth_a.continuous.comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const))).div_const 2).mul
        ((hf₂.continuous.comp continuous_snd).sub
          (hf₁.continuous.comp continuous_snd)))
    have hh := q.centered_space_time_pairing H hc
    dsimp only [H] at hh
    simp_rw [integral_const_mul] at hh
    rw [← hh]
    apply integral_congr_ae
    exact hmem.mono (fun tx hx => by
      dsimp only
      rw [(he tx.2 hx).2.1,(he tx.2 hx).2.2,sub_add_cancel])
  have hw := q.weak_equation G hG hp β β' K hβ hβ' hd hT
  rwa [htpart,hgpart,hp0] at hw

end ClassicalPeriodicScalarDensity
end
end LSV
