import LSV.WeakSpaceTimeDerivativeSlicing

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

abbrev supportedSpatialFibreTests (R : ℝ) :=
  {φ : smoothCompactTests // tsupport (φ : ℝ×ℝ→ℝ)⊆Metric.closedBall 0 R}

def spatialFibreTestJet (v : ℝ×ℝ) (R : ℝ) (φ : supportedSpatialFibreTests R) :
    C(Metric.closedBall (0:ℝ×ℝ) R,ℝ) × C(Metric.closedBall (0:ℝ×ℝ) R,ℝ) :=
  (⟨fun z=>φ.val z,φ.val.property.1.continuous.comp continuous_subtype_val⟩,
   ⟨fun z=>smoothTestDerivative v φ.val z,by
     have hd : ContDiff ℝ ∞ (smoothTestDerivative v φ.val):=
       (φ.val.property.1.fderiv_right (by simp)).clm_apply contDiff_const
     exact hd.continuous.comp continuous_subtype_val⟩)

/-- Separability of compact C1 jets gives one exceptional set for all tests
supported in one spatial ball. This does not intersect uncountably many
full-measure sets. -/
theorem weak_spatial_tests_common_ae_on_ball
    {X : Type*} [MeasurableSpace X] (κ : Measure X) [SFinite κ]
    (p D : X×(ℝ×ℝ)→ℝ) (hp : Integrable p (κ.prod volume))
    (hD : Integrable D (κ.prod volume)) (v : ℝ×ℝ) (R : ℝ)
    (hw : ∀ φ : smoothCompactTests,∀ᵐ t ∂κ,
      (∫ z,D (t,z)*φ z ∂volume)=-(∫ z,p (t,z)*smoothTestDerivative v φ z ∂volume)) :
    ∀ᵐ t ∂κ,∀ φ : smoothCompactTests,tsupport (φ : ℝ×ℝ→ℝ)⊆Metric.closedBall 0 R→
      (∫ z,D (t,z)*φ z ∂volume)=-(∫ z,p (t,z)*smoothTestDerivative v φ z ∂volume) := by
  let K:=Metric.closedBall (0:ℝ×ℝ) R
  let ν : Measure K:=volume.comap Subtype.val
  let A:=Set.range (spatialFibreTestJet v R)
  let φ0 : supportedSpatialFibreTests R:=⟨⟨fun _=>0,contDiff_const,by simp [HasCompactSupport]⟩,by simp⟩
  letI : Nonempty A:=⟨⟨spatialFibreTestJet v R φ0,mem_range_self _⟩⟩
  let F : X→A→ℝ:=fun t a=>
    (∫ z : K,p (t,z)*a.val.2 z ∂ν)+(∫ z : K,D (t,z)*a.val.1 z ∂ν)
  have hc : ∀ᵐ t ∂κ,Continuous (F t) := by
    filter_upwards [hp.prod_right_ae,hD.prod_right_ae] with t hpt hDt
    have hpi : Integrable (fun z : K=>p (t,z)) ν:=
      (integrableOn_iff_comap_subtypeVal Metric.isClosed_closedBall.measurableSet).mp hpt.restrict
    have hDi : Integrable (fun z : K=>D (t,z)) ν:=
      (integrableOn_iff_comap_subtypeVal Metric.isClosed_closedBall.measurableSet).mp hDt.restrict
    exact ((continuous_compact_L1_pairing _ hpi).comp (continuous_snd.comp continuous_subtype_val)).add
      ((continuous_compact_L1_pairing _ hDi).comp (continuous_fst.comp continuous_subtype_val))
  have hloc (u : ℝ×ℝ→ℝ) (φ : supportedSpatialFibreTests R) :
      (∫ z : K,u z*(spatialFibreTestJet v R φ).1 z ∂ν)=∫ z,u z*φ.val z := by
    change (∫ z : K,(fun z : ℝ×ℝ=>u z*φ.val z) z ∂volume.comap Subtype.val)=_
    rw [integral_subtype_comap (show MeasurableSet K from Metric.isClosed_closedBall.measurableSet)
      (fun z : ℝ×ℝ=>u z*φ.val z)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    simp only [image_eq_zero_of_notMem_tsupport (fun hh=>hz (φ.property hh)),mul_zero]
  have hlocD (u : ℝ×ℝ→ℝ) (φ : supportedSpatialFibreTests R) :
      (∫ z : K,u z*(spatialFibreTestJet v R φ).2 z ∂ν)=∫ z,u z*smoothTestDerivative v φ.val z := by
    change (∫ z : K,(fun z : ℝ×ℝ=>u z*smoothTestDerivative v φ.val z) z ∂volume.comap Subtype.val)=_
    rw [integral_subtype_comap (show MeasurableSet K from Metric.isClosed_closedBall.measurableSet)
      (fun z : ℝ×ℝ=>u z*smoothTestDerivative v φ.val z)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    change u z*fderiv ℝ (φ.val : ℝ×ℝ→ℝ) z v=0
    rw [fderiv_of_notMem_tsupport ℝ (fun hh=>hz (φ.property hh))]
    simp
  have he : ∀ a,∀ᵐ t ∂κ,F t a=0 := by
    intro a
    obtain ⟨φ,hφ⟩:=a.property
    filter_upwards [hw φ.val] with t ht
    dsimp [F]
    rw [←hφ]
    have hhP:=hlocD (fun z=>p (t,z)) φ
    have hhD:=hloc (fun z=>D (t,z)) φ
    linarith
  have hall:=continuous_test_family_common_ae F hc he
  filter_upwards [hall] with t ht
  intro φ hφ
  have hh:=ht ⟨spatialFibreTestJet v R ⟨φ,hφ⟩,mem_range_self _⟩
  dsimp [F] at hh
  have hhP:=hlocD (fun z=>p (t,z)) ⟨φ,hφ⟩
  have hhD:=hloc (fun z=>D (t,z)) ⟨φ,hφ⟩
  linarith

/-- One exceptional set for ALL compact spatial tests is obtained by a
countable exhaustion of the space, preserving the same p and D. -/
theorem weak_spatial_tests_common_ae
    {X : Type*} [MeasurableSpace X] (κ : Measure X) [SFinite κ]
    (p D : X×(ℝ×ℝ)→ℝ) (hp : Integrable p (κ.prod volume))
    (hD : Integrable D (κ.prod volume)) (v : ℝ×ℝ)
    (hw : ∀ φ : smoothCompactTests,∀ᵐ t ∂κ,
      (∫ z,D (t,z)*φ z ∂volume)=-(∫ z,p (t,z)*smoothTestDerivative v φ z ∂volume)) :
    ∀ᵐ t ∂κ,∀ φ : smoothCompactTests,
      (∫ z,D (t,z)*φ z ∂volume)=-(∫ z,p (t,z)*smoothTestDerivative v φ z ∂volume) := by
  have hall : ∀ᵐ t ∂κ,∀ N : ℕ,∀ φ : smoothCompactTests,
      tsupport (φ : ℝ×ℝ→ℝ)⊆Metric.closedBall 0 (N:ℝ)→
      (∫ z,D (t,z)*φ z ∂volume)=-(∫ z,p (t,z)*smoothTestDerivative v φ z ∂volume):=
    ae_all_iff.mpr (fun N=>weak_spatial_tests_common_ae_on_ball κ p D hp hD v N hw)
  filter_upwards [hall] with t ht
  intro φ
  obtain ⟨R,hR,hr⟩:=φ.property.2.isBounded.exists_pos_norm_lt
  obtain ⟨N,hN⟩:=exists_nat_gt R
  apply ht N φ
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ((hr z hz).trans hN).le

/-- Whole-space weak spatial derivatives have genuine spatial fibres on
one common full-measure set. No weak fibre identity is an input. -/
theorem weak_spaceTime_spatial_fibres (κ : Measure ℝ) [SFinite κ]
    (p D : ℝ×(ℝ×ℝ)→ℝ) (hp : Integrable p (κ.prod volume))
    (hD : Integrable D (κ.prod volume)) (v : ℝ×ℝ)
    (hw : ∀ ψ : smoothCompactSpaceTimeTests,
      (∫ w,D w*ψ w ∂κ.prod volume)=-(∫ w,p w*spaceTimeTestSpatialDerivative v ψ w ∂κ.prod volume)) :
    ∀ᵐ t ∂κ,Integrable (fun z=>p (t,z)) volume ∧ Integrable (fun z=>D (t,z)) volume ∧
      ∀ φ : smoothCompactTests,
      (∫ z,D (t,z)*φ z ∂volume)=-(∫ z,p (t,z)*smoothTestDerivative v φ z ∂volume) := by
  have hall:=weak_spatial_tests_common_ae κ p D hp hD v
    (weak_spaceTime_spatial_test_ae κ p D hp hD v hw)
  filter_upwards [hp.prod_right_ae,hD.prod_right_ae,hall] with t hpt hDt hwt
  exact ⟨hpt,hDt,hwt⟩

end
end LSV
