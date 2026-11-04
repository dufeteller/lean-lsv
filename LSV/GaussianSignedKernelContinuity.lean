import LSV.GaussianBridgeNormalization

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

def HasSpatialContinuousKernel (F : SignedParabolicKernel) (T : ℝ) : Prop :=
  ∀s t : ℝ,0≤s → s<t → t≤T → Continuous (fun xy : ℝ × ℝ=>F ((s,t),xy))

def signedGaussianBridgeIntegrand (F G : SignedParabolicKernel) (c s t : ℝ)
    (xy uw : ℝ × ℝ) : ℝ :=
  let V:=gaussianBridgeVariance c (uw.1-s) (t-uw.1)
  let z:=gaussianBridgeMean (uw.1-s) (t-uw.1) xy.1 xy.2+Real.sqrt V*uw.2
  Real.sqrt V*(F ((s,uw.1),(xy.1,z))*G ((uw.1,t),(z,xy.2)))

theorem signedGaussianBridgeIntegrand_measurable (F G : SignedParabolicKernel)
    (hF : Measurable F) (hG : Measurable G) (c s t : ℝ) (xy : ℝ × ℝ) :
    Measurable (signedGaussianBridgeIntegrand F G c s t xy) := by
  unfold signedGaussianBridgeIntegrand gaussianBridgeVariance gaussianBridgeMean
  apply Measurable.mul (by fun_prop)
  exact (hF.comp (by fun_prop)).mul (hG.comp (by fun_prop))

theorem signedGaussianBridgeIntegrand_bound
    (F G : SignedParabolicKernel) (T c α β A B : ℝ) (hc : 0<c) (hα : 0<α) (hβ : 0<β)
    (hA : 0≤A) (hB : 0≤B) (hFb : HasGaussianKernelBound F T c α A)
    (hGb : HasGaussianKernelBound G T c β B)
    (s t : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) (xy uw : ℝ × ℝ) (hu : uw.1∈Ioo s t) :
    ‖signedGaussianBridgeIntegrand F G c s t xy uw‖≤
      (A*B/Real.sqrt (2*Real.pi*(c*(t-s))))*
        (gaussianTimeKernel α (uw.1-s)*gaussianTimeKernel β (t-uw.1))*gaussianHeatKernel 1 uw.2 := by
  let V:=gaussianBridgeVariance c (uw.1-s) (t-uw.1)
  let z:=gaussianBridgeMean (uw.1-s) (t-uw.1) xy.1 xy.2+Real.sqrt V*uw.2
  have h1 := hFb s uw.1 hs hu.1 (hu.2.le.trans ht) xy.1 z
  have h2 := hGb uw.1 t (hs.trans hu.1.le) hu.2 ht z xy.2
  have hn := mul_le_mul h1 h2 (abs_nonneg _)
    (mul_nonneg hA (gaussianSpaceTimeKernel_pos c α (uw.1-s) (xy.1-z) hc hα (sub_pos.mpr hu.1)).le)
  have hh := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg V)
  have hbri := gaussianBridge_transformed_product c (uw.1-s) (t-uw.1) xy.1 xy.2 uw.2 hc
    (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)
  change Real.sqrt V*(gaussianHeatKernel (c*(uw.1-s)) (xy.1-z)*
    gaussianHeatKernel (c*(t-uw.1)) (z-xy.2))=_ at hbri
  rw [show (uw.1-s)+(t-uw.1)=t-s by ring] at hbri
  have hp := LSV.gaussianPDFReal_uniform_bound 0 (Real.toNNReal (c*(t-s))) (c*(t-s))
    (mul_pos hc (sub_pos.mpr hst)) (by rw [Real.coe_toNNReal _ (by positivity)]) (xy.1-xy.2)
  rw [← gaussianHeatKernel_eq_pdf _ _ (by positivity)] at hp
  have hα0 := (gaussianTimeKernel_pos α (uw.1-s) hα (sub_pos.mpr hu.1)).le
  have hβ0 := (gaussianTimeKernel_pos β (t-uw.1) hβ (sub_pos.mpr hu.2)).le
  have h10 := (gaussianHeatKernel_pos 1 uw.2 (by norm_num)).le
  change |Real.sqrt V*(F ((s,uw.1),(xy.1,z))*G ((uw.1,t),(z,xy.2)))|≤_
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg V),abs_mul]
  apply hh.trans
  simp only [gaussianSpaceTimeKernel]
  calc
    _ = A*B*(gaussianTimeKernel α (uw.1-s)*gaussianTimeKernel β (t-uw.1))*
        (Real.sqrt V*(gaussianHeatKernel (c*(uw.1-s)) (xy.1-z)*
          gaussianHeatKernel (c*(t-uw.1)) (z-xy.2))) := by ring
    _ = A*B*(gaussianTimeKernel α (uw.1-s)*gaussianTimeKernel β (t-uw.1))*
        (gaussianHeatKernel (c*(t-s)) (xy.1-xy.2)*gaussianHeatKernel 1 uw.2) := by rw [hbri]
    _ ≤ A*B*(gaussianTimeKernel α (uw.1-s)*gaussianTimeKernel β (t-uw.1))*
        ((1/Real.sqrt (2*Real.pi*(c*(t-s))))*gaussianHeatKernel 1 uw.2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp h10) (by positivity)
    _ = _ := by ring

/-- Continuity of the actual time-space convolution. Standardizing the Gaussian
bridge yields a fixed integrable majorant on the whole open time interval;
no nonintegrable pointwise bound at either endpoint is used. -/
theorem signedParabolicConvolution_continuous_spatial
    (F G : SignedParabolicKernel) (hF : Measurable F) (hG : Measurable G)
    (T c α β A B : ℝ) (hc : 0<c) (hα : 0<α) (hβ : 0<β) (hA : 0≤A) (hB : 0≤B)
    (hFb : HasGaussianKernelBound F T c α A) (hGb : HasGaussianKernelBound G T c β B)
    (hFc : HasSpatialContinuousKernel F T) (hGc : HasSpatialContinuousKernel G T) :
    HasSpatialContinuousKernel (signedParabolicConvolution F G) T := by
  intro s t hs hst ht
  let μ : Measure (ℝ × ℝ):=(volume.restrict (Ioc s t)).prod volume
  let D : ℝ × ℝ→ℝ:=fun uw=>(A*B/Real.sqrt (2*Real.pi*(c*(t-s))))*
    (gaussianTimeKernel α (uw.1-s)*gaussianTimeKernel β (t-uw.1))*gaussianHeatKernel 1 uw.2
  have htime : IntervalIntegrable (fun u=>gaussianTimeKernel α (u-s)*gaussianTimeKernel β (t-u)) volume s t := by
    have hh := ((gaussianTimeKernel_convolution α β (t-s) hα hβ (sub_pos.mpr hst)).1).comp_add_left (-s)
    convert hh using 1
    · funext u
      congr 2 <;> ring
    · ring
    · ring
  have hDi : Integrable D μ :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp htime).const_mul _).mul_prod
      (gaussianHeatKernel_integrable 1 (by norm_num))
  have huae : ∀ᵐ uw ∂μ,uw.1∈Ioo s t := by
    apply Measure.quasiMeasurePreserving_fst.ae
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hnorm (xy : ℝ × ℝ) : ∀ᵐ uw ∂μ,‖signedGaussianBridgeIntegrand F G c s t xy uw‖≤D uw := by
    filter_upwards [huae] with uw hu
    exact signedGaussianBridgeIntegrand_bound F G T c α β A B hc hα hβ hA hB hFb hGb s t hs hst ht xy uw hu
  have hmeas (xy : ℝ × ℝ) : AEStronglyMeasurable (signedGaussianBridgeIntegrand F G c s t xy) μ :=
    (signedGaussianBridgeIntegrand_measurable F G hF hG c s t xy).aestronglyMeasurable
  have hci : ∀ᵐ uw ∂μ,Continuous (fun xy=>signedGaussianBridgeIntegrand F G c s t xy uw) := by
    filter_upwards [huae] with uw hu
    let z : ℝ × ℝ→ℝ:=fun xy=>gaussianBridgeMean (uw.1-s) (t-uw.1) xy.1 xy.2+
      Real.sqrt (gaussianBridgeVariance c (uw.1-s) (t-uw.1))*uw.2
    have hz : Continuous z := by unfold z gaussianBridgeMean;fun_prop
    exact continuous_const.mul (((hFc s uw.1 hs hu.1 (hu.2.le.trans ht)).comp (continuous_fst.prodMk hz)).mul
      ((hGc uw.1 t (hs.trans hu.1.le) hu.2 ht).comp (hz.prodMk continuous_snd)))
  have hcont := continuous_of_dominated hmeas hnorm hDi hci
  convert hcont using 1
  funext xy
  have hi := hDi.mono' (hmeas xy) (hnorm xy)
  rw [integral_prod _ hi]
  change (∫u in s..t,∫z,F ((s,u),(xy.1,z))*G ((u,t),(z,xy.2)))=
    ∫u in Ioc s t,∫w,signedGaussianBridgeIntegrand F G c s t xy (u,w)
  rw [intervalIntegral.integral_of_le hst.le]
  apply integral_congr_ae
  have hu : ∀ᵐ u ∂volume.restrict (Ioc s t),u∈Ioo s t := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hu] with u hut
  exact (integral_gaussianBridge_standardize
    (fun z=>F ((s,u),(xy.1,z))*G ((u,t),(z,xy.2)))
    (gaussianBridgeMean (u-s) (t-u) xy.1 xy.2) (gaussianBridgeVariance c (u-s) (t-u))
    (gaussianBridgeVariance_pos c (u-s) (t-u) hc (sub_pos.mpr hut.1) (sub_pos.mpr hut.2))).symm

end
end LSV
