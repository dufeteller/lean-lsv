import LSV.LocalWeakSpatialTestsCommonAE
import LSV.DensityRootWeakGradientLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- A fixed spatial test has a fibre identity almost everywhere in time.
The time measure may be a positive-time restriction; no time derivative
of p or D is used. -/
theorem lp_weak_spaceTime_spatial_test_ae (κ : Measure ℝ) [IsFiniteMeasure κ]
    (r s : ℝ) (hrs : r.HolderConjugate s)
    (p D : ℝ×(ℝ×ℝ)→ℝ) (hp : MemLp p (ENNReal.ofReal r) (κ.prod volume))
    (hD : MemLp D (ENNReal.ofReal r) (κ.prod volume)) (v : ℝ×ℝ)
    (hw : ∀ ψ : smoothCompactSpaceTimeTests,
      (∫ w,D w*ψ w ∂κ.prod volume)=-(∫ w,p w*spaceTimeTestSpatialDerivative v ψ w ∂κ.prod volume))
    (φ : smoothCompactTests) :
    ∀ᵐ t ∂κ,(∫ z,D (t,z)*φ z ∂volume)=-(∫ z,p (t,z)*smoothTestDerivative v φ z ∂volume) := by
  letI : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal s):=hrs.ennrealOfReal
  let P : ℝ→ℝ:=fun t=>∫ z,p (t,z)*smoothTestDerivative v φ z ∂volume
  let Q : ℝ→ℝ:=fun t=>∫ z,D (t,z)*φ z ∂volume
  have hφd : ContDiff ℝ ∞ (smoothTestDerivative v φ):=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨A,hA⟩:=φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  obtain ⟨B,hB⟩:=(φ.property.2.fderiv_apply ℝ v).exists_bound_of_continuous hφd.continuous
  have hmφ : MemLp (φ : ℝ×ℝ→ℝ) (ENNReal.ofReal s) volume:=
    φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2
  have hmdφ : MemLp (smoothTestDerivative v φ) (ENNReal.ofReal s) volume:=
    hφd.continuous.memLp_of_hasCompactSupport (φ.property.2.fderiv_apply ℝ v)
  have hiQ : Integrable (fun w=>D w*φ w.2) (κ.prod volume):=
    memLp_one_iff_integrable.mp (hD.fun_mul (hmφ.comp_snd κ))
  have hiP : Integrable (fun w=>p w*smoothTestDerivative v φ w.2) (κ.prod volume):=
    memLp_one_iff_integrable.mp (hp.fun_mul (hmdφ.comp_snd κ))
  have hPi : Integrable P κ:=hiP.integral_prod_left
  have hQi : Integrable Q κ:=hiQ.integral_prod_left
  have he : ∀ᵐ t ∂κ,P t+Q t=0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hPi.add hQi).locallyIntegrable
    intro α hα hcα
    obtain ⟨C,hC⟩:=hcα.exists_bound_of_continuous hα.continuous
    have hαP:=hiP.bdd_mul (hα.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ (fun w=>hC w.1))
    have hαQ:=hiQ.bdd_mul (hα.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ (fun w=>hC w.1))
    simp only [Function.comp_def] at hαP hαQ
    have hPairP : (∫ w,α w.1*(p w*smoothTestDerivative v φ w.2) ∂κ.prod volume)=
        ∫ t,α t*P t ∂κ := by
      rw [integral_prod _ hαP]
      apply integral_congr_ae
      refine ae_of_all _ (fun t=>?_)
      change (∫ z : ℝ×ℝ,α t*(p (t,z)*smoothTestDerivative v φ z) ∂volume)=α t*P t
      exact integral_const_mul (α t) _
    have hPairQ : (∫ w,α w.1*(D w*φ w.2) ∂κ.prod volume)=∫ t,α t*Q t ∂κ := by
      rw [integral_prod _ hαQ]
      apply integral_congr_ae
      refine ae_of_all _ (fun t=>?_)
      change (∫ z : ℝ×ℝ,α t*(D (t,z)*φ z) ∂volume)=α t*Q t
      exact integral_const_mul (α t) _
    have hh:=hw (compactSpaceTimeTensor α hα hcα φ)
    simp only [compactSpaceTimeTensor_derivative] at hh
    have hLeft : (fun w=>D w*compactSpaceTimeTensor α hα hcα φ w)=
        (fun w=>α w.1*(D w*φ w.2)):=by ext w;dsimp [compactSpaceTimeTensor];ring
    have hRight : (fun w=>p w*(α w.1*smoothTestDerivative v φ w.2))=
        (fun w=>α w.1*(p w*smoothTestDerivative v φ w.2)):=by ext w;ring
    rw [hLeft,hRight,hPairP,hPairQ] at hh
    simp only [smul_eq_mul,Pi.add_apply,mul_add]
    rw [integral_add (hPi.bdd_mul hα.continuous.aestronglyMeasurable (ae_of_all _ hC))
      (hQi.bdd_mul hα.continuous.aestronglyMeasurable (ae_of_all _ hC))]
    linarith
  filter_upwards [he] with t ht
  dsimp only [P,Q] at ht
  linarith

/-- The actual Lr space-time bound yields Lr and local integrability of
almost every spatial fibre, without global L1 integrability of the root. -/
theorem memLp_spatial_fibres (κ : Measure ℝ) [SFinite κ]
    (f : ℝ×(ℝ×ℝ)→ℝ) (r : ℝ) (hr : 1<r)
    (hf : MemLp f (ENNReal.ofReal r) (κ.prod volume)) :
    ∀ᵐ t ∂κ, MemLp (fun z=>f (t,z)) (ENNReal.ofReal r) volume ∧
      LocallyIntegrable (fun z=>f (t,z)) volume := by
  have hr0:0<r:=by linarith
  have hpower:Integrable (fun w=>‖f w‖^r) (κ.prod volume):=by
    simpa only [ENNReal.toReal_ofReal hr0.le] using
      (integrable_norm_rpow_iff hf.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top).mpr hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left,hpower.prod_right_ae] with t hfm hfi
  have hm:MemLp (fun z=>f (t,z)) (ENNReal.ofReal r) volume:=by
    apply (integrable_norm_rpow_iff hfm (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hr0.le] using hfi
  refine ⟨hm,hm.locallyIntegrable ?_⟩
  simpa only [←ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le

/-- Every compact spatial test holds on one common full-measure set of
times. Both functions need only belong to Lr globally, as the roots and
their derivatives do; no hidden root L1 assumption is inserted. -/
theorem lp_weak_spaceTime_spatial_fibres (κ : Measure ℝ) [IsFiniteMeasure κ]
    (r s : ℝ) (hrs : r.HolderConjugate s)
    (p D : ℝ×(ℝ×ℝ)→ℝ)
    (hp : MemLp p (ENNReal.ofReal r) (κ.prod volume))
    (hD : MemLp D (ENNReal.ofReal r) (κ.prod volume)) (v : ℝ×ℝ)
    (hw : ∀ ψ : smoothCompactSpaceTimeTests,
      (∫ w,D w*ψ w ∂κ.prod volume)=-(∫ w,p w*spaceTimeTestSpatialDerivative v ψ w ∂κ.prod volume)) :
    ∀ᵐ t ∂κ,HasWeakDirectionalDerivative (fun z=>p (t,z)) (fun z=>D (t,z)) v := by
  have hpf:=memLp_spatial_fibres κ p r hrs.lt hp
  have hDf:=memLp_spatial_fibres κ D r hrs.lt hD
  have hall:=weak_spatial_tests_common_ae_local κ p D
    (hpf.mono (fun t ht=>ht.2)) (hDf.mono (fun t ht=>ht.2)) v
    (lp_weak_spaceTime_spatial_test_ae κ r s hrs p D hp hD v hw)
  filter_upwards [hpf,hDf,hall] with t hpt hDt hwt
  exact ⟨hpt.2,hDt.2,hwt⟩

end
end LSV
