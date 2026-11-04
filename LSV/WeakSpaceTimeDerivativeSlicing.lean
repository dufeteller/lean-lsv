import LSV.SmoothCompactSpaceTimeTests
import LSV.SmoothWeakDerivative
import LSV.WeakTorusEntropyTestDensity

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Separated tests are actual smooth compact space-time tests. -/
def compactSpaceTimeTensor (α : ℝ→ℝ) (hα : ContDiff ℝ ∞ α) (hcα : HasCompactSupport α)
    (φ : smoothCompactTests) : smoothCompactSpaceTimeTests :=
  ⟨fun w=>α w.1*φ w.2,(hα.comp contDiff_fst).mul (φ.property.1.comp contDiff_snd),by
    apply HasCompactSupport.intro (hcα.prod φ.property.2)
    intro w hw
    by_cases ht : w.1∈tsupport α
    · have hz : w.2∉tsupport (φ : ℝ×ℝ→ℝ):=fun hz=>hw ⟨ht,hz⟩
      simp only [image_eq_zero_of_notMem_tsupport hz,mul_zero]
    · simp only [image_eq_zero_of_notMem_tsupport ht,zero_mul]⟩

theorem compactSpaceTimeTensor_derivative (α : ℝ→ℝ) (hα : ContDiff ℝ ∞ α)
    (hcα : HasCompactSupport α) (φ : smoothCompactTests) (v : ℝ×ℝ) (w : ℝ×(ℝ×ℝ)) :
    spaceTimeTestSpatialDerivative v (compactSpaceTimeTensor α hα hcα φ) w=
      α w.1*smoothTestDerivative v φ w.2 := by
  have hA:=(hα.differentiable (by simp) w.1).hasDerivAt.hasFDerivAt.comp w
    (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).hasFDerivAt
  have hB:=(φ.property.1.differentiable (by simp) w.2).hasFDerivAt.comp w
    (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).hasFDerivAt
  have hh:=congrArg (fun A : (ℝ×(ℝ×ℝ))→L[ℝ]ℝ=>A (0,v)) (hA.mul hB).fderiv
  simpa [spaceTimeTestSpatialDerivative,compactSpaceTimeTensor,smoothTestDerivative,Function.comp_def,Pi.mul_def] using hh

/-- A fixed spatial test has a fibre identity almost everywhere in time.
The time measure may be a positive-time restriction; no time derivative
of p or D is used. -/
theorem weak_spaceTime_spatial_test_ae (κ : Measure ℝ) [SFinite κ]
    (p D : ℝ×(ℝ×ℝ)→ℝ) (hp : Integrable p (κ.prod volume))
    (hD : Integrable D (κ.prod volume)) (v : ℝ×ℝ)
    (hw : ∀ ψ : smoothCompactSpaceTimeTests,
      (∫ w,D w*ψ w ∂κ.prod volume)=-(∫ w,p w*spaceTimeTestSpatialDerivative v ψ w ∂κ.prod volume))
    (φ : smoothCompactTests) :
    ∀ᵐ t ∂κ,(∫ z,D (t,z)*φ z ∂volume)=-(∫ z,p (t,z)*smoothTestDerivative v φ z ∂volume) := by
  let P : ℝ→ℝ:=fun t=>∫ z,p (t,z)*smoothTestDerivative v φ z ∂volume
  let Q : ℝ→ℝ:=fun t=>∫ z,D (t,z)*φ z ∂volume
  have hφd : ContDiff ℝ ∞ (smoothTestDerivative v φ):=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨A,hA⟩:=φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  obtain ⟨B,hB⟩:=(φ.property.2.fderiv_apply ℝ v).exists_bound_of_continuous hφd.continuous
  have hiQ : Integrable (fun w=>D w*φ w.2) (κ.prod volume):=
    hD.mul_bdd (φ.property.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ (fun w=>hA w.2))
  have hiP : Integrable (fun w=>p w*smoothTestDerivative v φ w.2) (κ.prod volume):=
    hp.mul_bdd (hφd.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ (fun w=>hB w.2))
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

end
end LSV
