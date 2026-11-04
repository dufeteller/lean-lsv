import LSV.Classical.CenteredCalibratedFluxIdentity
import LSV.CompactCenteredTestJets
import LSV.Classical.TorusLawWeakEquation

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The four actual periodic fluxes in one common physical space. -/
def centeredActualFluxes (L : S.StrongDensityLimit) (i : Fin 4) : ℝ×(ℝ×ℝ)→ℝ :=
  centeredSpaceTimeField g.initial.Lx g.initial.Ly
    (fun w=>g.limitGeneratorFluxes L.density i ((w.1,w.2.1),w.2.2))

def centeredActualGeneratorKernel (L : S.StrongDensityLimit) (β : ℝ→ℝ)
    (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  ∑ i : Fin 4,generatorTestWeights β φ i w*S.centeredActualFluxes L i w

theorem occupationBase_integrable_of_activeJoint (F : (ℝ×ℝ)×ℝ→ℝ)
    (hF : Integrable F (activeJointMeasure g.T g.initial.Lx g.initial.Ly)) :
    Integrable (fun w : ℝ×(ℝ×ℝ)=>F ((w.1,w.2.1),w.2.2)) S.occupationBase := by
  have hi:=associated_to_rect_integrable g.T g.initial.Lx g.initial.Ly F hF
  have he : activeTimeMeasure g.T=compactTimeMeasure g.T:=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=(volume : Measure ℝ)))
  change Integrable _ ((activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly)) at hi
  rw [he] at hi
  exact hi

/-- Each genuine flux is integrable after centring. -/
theorem centeredActualFluxes_integrable (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (i : Fin 4) :
    Integrable (S.centeredActualFluxes L i)
      ((compactTimeMeasure g.T).prod (volume : Measure (ℝ×ℝ))) := by
  have hOther:=S.remaining_generator_flux_L1_limits hg L
  have hMix:=S.associated_mixed_flux_L1_tendsto hg L.index L.strict_index L.density
    L.strong L.nonnegative L.support
  have hi : Integrable (g.limitGeneratorFluxes L.density i)
      (activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
    fin_cases i
    · exact hOther.1.1
    · exact hMix.1
    · exact hOther.2.1.1
    · exact hOther.2.2.1
  exact (centeredSpaceTimeField_integrable_and_integral (compactTimeMeasure g.T)
    g.initial.Lx g.initial.Ly _ (S.occupationBase_integrable_of_activeJoint _ hi)).1

/-- Exact identity of the generator pairing with a compact physical test.
All jets are transferred through the actual periodization, also at seams. -/
theorem centeredActualGeneratorKernel_lift (L : S.StrongDensityLimit)
    (R : ℝ) (hRx : R<g.initial.Lx/2) (hRy : R<g.initial.Ly/2)
    (φ : ℝ×ℝ→ℝ) (hzx : ∀ z,R≤|z.1|→φ z=0) (hzy : ∀ z,R≤|z.2|→φ z=0)
    (β : ℝ→ℝ) :
    centeredSpaceTimeField g.initial.Lx g.initial.Ly
      (fun w=>g.limitGeneratorKernel L.density β
        (compactCenteredTestLift g.initial.Lx g.initial.Ly φ) ((w.1,w.2.1),w.2.2))=
      S.centeredActualGeneratorKernel L β φ := by
  funext w
  by_cases hw : w.2+(g.initial.Lx/2,g.initial.Ly/2)∈Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly
  · dsimp only [centeredSpaceTimeField,centeredActualGeneratorKernel,centeredActualFluxes]
    simp only [indicator_of_mem hw,ClassicalPeriodicScalarCurve.limitGeneratorKernel]
    apply Finset.sum_congr rfl
    intro i _
    have he:=compactCenteredTestLift_weights g.initial.Lx g.initial.Ly R
      g.initial.hLx g.initial.hLy hRx hRy φ hzx hzy β w.1
      (w.2+(g.initial.Lx/2,g.initial.Ly/2)) hw i
    simp only [add_sub_cancel_right] at he
    rw [he]
  · dsimp only [centeredSpaceTimeField,centeredActualGeneratorKernel,centeredActualFluxes]
    simp only [indicator_of_notMem hw,mul_zero,Finset.sum_const_zero]

/-- Actual periodic equation written wholly on the physical plane, with
its true centred initial law. This identity is available whenever the
compact test support lies strictly within the expanding cell. -/
theorem centered_actual_weak_equation (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (R : ℝ)
    (hRx : R<g.initial.Lx/2) (hRy : R<g.initial.Ly/2)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzx : ∀ z,R≤|z.1|→φ z=0) (hzy : ∀ z,R≤|z.2|→φ z=0)
    (β β' : ℝ→ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hd : ∀ t,HasDerivAt β (β' t) t) (hT : β g.T=0) :
    Integrable (fun w=>β' w.1*φ w.2*S.centeredDensity L w)
      ((compactTimeMeasure g.T).prod (volume : Measure (ℝ×ℝ))) ∧
    Integrable (S.centeredActualGeneratorKernel L β φ)
      ((compactTimeMeasure g.T).prod (volume : Measure (ℝ×ℝ))) ∧
    (∫ w,β' w.1*φ w.2*S.centeredDensity L w ∂(compactTimeMeasure g.T).prod volume)+
      (∫ w,S.centeredActualGeneratorKernel L β φ w ∂(compactTimeMeasure g.T).prod volume)+
      β 0*(∫ z,φ z ∂(S.centeredLaw hg L 0 : Measure (ℝ×ℝ)))=0 := by
  let Q:=compactCenteredTestLift g.initial.Lx g.initial.Ly φ
  have hQ : ContDiff ℝ ∞ Q := compactCenteredTestLift_smooth g.initial.Lx g.initial.Ly R
    g.initial.hLx g.initial.hLy φ hφ hzx hzy
  have hpQ:=compactCenteredTestLift_periodic g.initial.Lx g.initial.Ly φ
  have hiT:=S.occupationBase_integrable_of_activeJoint _
    (S.actual_density_test_pairing_tendsto L β' hβ' Q hQ.continuous).2.1
  have hiG:=S.occupationBase_integrable_of_activeJoint _
    (S.actual_generator_pairing_tendsto hg L β hβ.continuous Q hQ).2.1
  obtain ⟨hit,het⟩:=centeredSpaceTimeField_integrable_and_integral (compactTimeMeasure g.T)
    g.initial.Lx g.initial.Ly _ hiT
  obtain ⟨hig,heg⟩:=centeredSpaceTimeField_integrable_and_integral (compactTimeMeasure g.T)
    g.initial.Lx g.initial.Ly _ hiG
  have hetest : centeredSpaceTimeField g.initial.Lx g.initial.Ly
      (fun w : ℝ×(ℝ×ℝ)=>β' w.1*Q w.2*L.density w)=
      (fun w=>β' w.1*φ w.2*S.centeredDensity L w) := by
    funext w
    by_cases hw : w.2+(g.initial.Lx/2,g.initial.Ly/2)∈Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly
    · have he:=(compactCenteredTestLift_jets g.initial.Lx g.initial.Ly R
        g.initial.hLx g.initial.hLy hRx hRy φ hzx hzy
        (w.2+(g.initial.Lx/2,g.initial.Ly/2)) hw).1
      simp only [add_sub_cancel_right] at he
      change (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
        (fun z=>β' w.1*Q z*L.density (w.1,z)) (w.2+(g.initial.Lx/2,g.initial.Ly/2))=_
      rw [indicator_of_mem hw]
      change β' w.1*Q (w.2+(g.initial.Lx/2,g.initial.Ly/2))*L.density
        (w.1,w.2+(g.initial.Lx/2,g.initial.Ly/2))=_
      change Q (w.2+(g.initial.Lx/2,g.initial.Ly/2))=φ w.2 at he
      rw [he]
      exact congrArg (fun z=>β' w.1*φ w.2*z)
        (indicator_of_mem hw (fun z=>L.density (w.1,z))).symm
    · change (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
        (fun z=>β' w.1*Q z*L.density (w.1,z)) (w.2+(g.initial.Lx/2,g.initial.Ly/2))=
        β' w.1*φ w.2*(Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
          (fun z=>L.density (w.1,z)) (w.2+(g.initial.Lx/2,g.initial.Ly/2))
      simp only [indicator_of_notMem hw,mul_zero]
  change Integrable (centeredSpaceTimeField g.initial.Lx g.initial.Ly
    (fun w=>β' w.1*Q w.2*L.density w)) _ at hit
  change (∫ w,centeredSpaceTimeField g.initial.Lx g.initial.Ly
    (fun w=>β' w.1*Q w.2*L.density w) w ∂_)=_ at het
  rw [hetest] at hit het
  have hegen:=S.centeredActualGeneratorKernel_lift L R hRx hRy φ hzx hzy β
  change Integrable (centeredSpaceTimeField g.initial.Lx g.initial.Ly
    (fun w=>g.limitGeneratorKernel L.density β Q ((w.1,w.2.1),w.2.2))) _ at hig
  change (∫ w,centeredSpaceTimeField g.initial.Lx g.initial.Ly
    (fun w=>g.limitGeneratorKernel L.density β Q ((w.1,w.2.1),w.2.2)) w ∂_)=_ at heg
  rw [hegen] at hig heg
  have hini : (∫ z,φ z ∂(S.centeredLaw hg L 0 : Measure (ℝ×ℝ)))=
      densityTestPairing g.initial.Lx g.initial.Ly g.initial.p Q := by
    rw [S.centeredLaw_initial hg L,integral_map_of_stronglyMeasurable
      ((measurable_fst.sub_const _).prodMk (measurable_snd.sub_const _)) hφ.continuous.stronglyMeasurable]
    rw [ClassicalPeriodicScalarCurve.initialRectangleMeasure,integral_withDensity_ofReal _ _
      g.initial.sp.continuous.measurable.aemeasurable (ae_of_all _ (fun z=>(g.initial.pp z).le))]
    rw [densityTestPairing,rectIntegral_eq_product_integral g.initial.Lx g.initial.Ly _
      (show Continuous (fun z=>g.initial.p z*Q z) from g.initial.sp.continuous.mul hQ.continuous)]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with z hzx' hzy'
    have hz : z∈Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly:=⟨hzx',hzy'⟩
    have he:=(compactCenteredTestLift_jets g.initial.Lx g.initial.Ly R
      g.initial.hLx g.initial.hLy hRx hRy φ hzx hzy z hz).1
    change g.initial.p z*φ (z.1-g.initial.Lx/2,z.2-g.initial.Ly/2)=g.initial.p z*Q z
    change Q z=φ (z-(g.initial.Lx/2,g.initial.Ly/2)) at he
    rw [he]
    rfl
  refine ⟨hit,hig,?_⟩
  rw [het,heg,hini]
  change (∫ w,β' w.1*Q w.2*L.density w ∂S.occupationBase)+
    (∫ w,g.limitGeneratorKernel L.density β Q ((w.1,w.2.1),w.2.2) ∂S.occupationBase)+
    β 0*densityTestPairing g.initial.Lx g.initial.Ly g.initial.p Q=0
  rw [S.occupationBase_integral_as_activeJoint,S.occupationBase_integral_as_activeJoint]
  exact S.actual_weak_identity_smooth_periodic hg L Q hQ hpQ β β' K hβ hβ' hd hT

end ClassicalSelectedFiniteDensitySequence
end
end LSV
