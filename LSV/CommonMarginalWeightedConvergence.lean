import LSV.WeakConditionalFields
import LSV.MollifierApproximation
import LSV.MarginalConvergence
import LSV.DensityRootStrongConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The common marginal fixes the integral of every integrable scalar
multiplier, including an unbounded score. -/
theorem common_marginal_multiplier_integral (p : X×Y→ℝ) (q S : X→ℝ)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ z ∂μ.prod ν,0≤p z)
    (hm : ∀ᵐ x ∂μ,(∫ y,p (x,y) ∂ν)=q x)
    (hS : AEStronglyMeasurable S μ) (hqS : Integrable (fun x=>q x*S x) μ) :
    Integrable (fun z=>S z.1*p z) (μ.prod ν) ∧
      (∫ z,S z.1*p z ∂μ.prod ν)=∫ x,q x*S x ∂μ := by
  have hi:=integrable_conditional_lift p q S hp hp0 hm hS hqS
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hm] with x hx
  rw [integral_const_mul,hx,mul_comm]

/-- A common marginal upgrades strong L1 to strong L1 after multiplication
by ANY scalar field integrable against that marginal. No higher moment,
a.e. convergence, bounded score, or change of subsequence is assumed.
The internal subsequence argument proves convergence of the entire sequence. -/
theorem common_marginal_weighted_L1 (pn : ℕ→X×Y→ℝ) (p : X×Y→ℝ) (q S : X→ℝ)
    (hpn : ∀ n,Integrable (pn n) (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hpn0 : ∀ n,∀ᵐ z ∂μ.prod ν,0≤pn n z) (hp0 : ∀ᵐ z ∂μ.prod ν,0≤p z)
    (hmn : ∀ n,∀ᵐ x ∂μ,(∫ y,pn n (x,y) ∂ν)=q x)
    (hm : ∀ᵐ x ∂μ,(∫ y,p (x,y) ∂ν)=q x)
    (hS : AEStronglyMeasurable S μ) (hqS : Integrable (fun x=>q x*S x) μ)
    (ht : Tendsto (fun n=>∫ z,|pn n z-p z| ∂μ.prod ν) atTop (𝓝 0)) :
    (∀ n,Integrable (fun z=>S z.1*pn n z) (μ.prod ν)) ∧
    Integrable (fun z=>S z.1*p z) (μ.prod ν) ∧
    Tendsto (fun n=>∫ z,|S z.1*pn n z-S z.1*p z| ∂μ.prod ν) atTop (𝓝 0) := by
  have hq0 : ∀ᵐ x ∂μ,0≤q x:=by
    filter_upwards [hm,Measure.ae_ae_of_ae_prod hp0] with x hx hy
    rw [←hx]
    exact integral_nonneg_of_ae hy
  have hqA : Integrable (fun x=>q x*|S x|) μ:=by
    apply hqS.abs.congr
    filter_upwards [hq0] with x hx
    simp only [abs_mul,abs_of_nonneg hx]
  have hni (n : ℕ):=common_marginal_multiplier_integral (pn n) q S (hpn n) (hpn0 n) (hmn n) hS hqS
  have hi:=common_marginal_multiplier_integral p q S hp hp0 hm hS hqS
  have hani (n : ℕ):=common_marginal_multiplier_integral (pn n) q (fun x=>|S x|)
    (hpn n) (hpn0 n) (hmn n) hS.norm hqA
  have hai:=common_marginal_multiplier_integral p q (fun x=>|S x|) hp hp0 hm hS.norm hqA
  refine ⟨fun n=>(hni n).1,hi.1,?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,hms,hae⟩:=exists_subsequence_ae_of_L1 (fun n=>pn (ns n)) p
    (fun n=>hpn (ns n)) hp (ht.comp hns)
  have hmass : Tendsto (fun n=>∫ z,|S z.1| *pn (ns (ms n)) z ∂μ.prod ν)
      atTop (𝓝 (∫ z,|S z.1| *p z ∂μ.prod ν)):=by
    simpa only [(hani _).2,hai.2] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>∫ x,q x*|S x| ∂μ) atTop (𝓝 (∫ x,q x*|S x| ∂μ)))
  have hh:=nonnegative_L1_of_mass_convergence
    (fun n z=>|S z.1| *pn (ns (ms n)) z) (fun z=>|S z.1| *p z)
    (fun n=>(hani (ns (ms n))).1) hai.1
    (fun n=>(hpn0 (ns (ms n))).mono (fun z hz=>mul_nonneg (abs_nonneg _) hz))
    (hp0.mono (fun z hz=>mul_nonneg (abs_nonneg _) hz))
    (hae.mono (fun z hz=>hz.const_mul |S z.1|)) hmass
  refine ⟨ms,hh.congr' (Eventually.of_forall (fun n=>?_))⟩
  apply integral_congr_ae
  exact ae_of_all _ (fun z=>by
    change |(|S z.1| * pn (ns (ms n)) z - |S z.1| * p z)| =
      |S z.1 * pn (ns (ms n)) z-S z.1 * p z|
    simp only [←mul_sub,abs_mul,abs_abs])

/-- The scalar-score term in a calibrated square-root gradient converges
strongly in L2 from a common marginal and its SECOND score moment alone.
This consumes no moment of conditional weights and preserves M3's beta. -/
theorem common_marginal_root_multiplier_strong_L2
    (pn : ℕ→X×Y→ℝ) (p : X×Y→ℝ) (q S : X→ℝ)
    (hpn : ∀ n,Integrable (pn n) (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hpn0 : ∀ n,∀ᵐ z ∂μ.prod ν,0≤pn n z) (hp0 : ∀ᵐ z ∂μ.prod ν,0≤p z)
    (hmn : ∀ n,∀ᵐ x ∂μ,(∫ y,pn n (x,y) ∂ν)=q x)
    (hm : ∀ᵐ x ∂μ,(∫ y,p (x,y) ∂ν)=q x)
    (hS : AEStronglyMeasurable S μ) (hqS2 : Integrable (fun x=>q x*(S x)^2) μ)
    (ht : Tendsto (fun n=>∫ z,|pn n z-p z| ∂μ.prod ν) atTop (𝓝 0)) :
    (∀ n,MemLp (fun z=>S z.1*(pn n z)^(1/2:ℝ)) 2 (μ.prod ν)) ∧
    MemLp (fun z=>S z.1*(p z)^(1/2:ℝ)) 2 (μ.prod ν) ∧
    Tendsto (fun n=>∫ z,|S z.1*(pn n z)^(1/2:ℝ)-S z.1*(p z)^(1/2:ℝ)|^2
      ∂μ.prod ν) atTop (𝓝 0) := by
  obtain ⟨hni,hi,hlim⟩:=common_marginal_weighted_L1 pn p q (fun x=>(S x)^2)
    hpn hp hpn0 hp0 hmn hm (hS.pow 2) hqS2 ht
  have hmemp (f : X×Y→ℝ) (hf : Integrable f (μ.prod ν)) (hf0 : ∀ᵐ z ∂μ.prod ν,0≤f z)
      (hfi : Integrable (fun z=>(S z.1)^2*f z) (μ.prod ν)) :
      MemLp (fun z=>S z.1*(f z)^(1/2:ℝ)) 2 (μ.prod ν):=by
    apply (memLp_two_iff_integrable_sq
      (hS.comp_fst.mul (hf.aemeasurable.pow_const (1/2:ℝ)).aestronglyMeasurable)).mpr
    apply hfi.congr
    filter_upwards [hf0] with z hz
    change S z.1 ^ 2 * f z = (S z.1 * f z ^ (1/2:ℝ)) ^ 2
    rw [mul_pow,←Real.rpow_two (f z ^ (1/2:ℝ)),←Real.rpow_mul hz]
    norm_num
  have hn:=fun n=>hmemp (pn n) (hpn n) (hpn0 n) (hni n)
  have h:=hmemp p hp hp0 hi
  refine ⟨hn,h,?_⟩
  have hb (n : ℕ) : ∀ᵐ z ∂μ.prod ν,
      |S z.1*(pn n z)^(1/2:ℝ)-S z.1*(p z)^(1/2:ℝ)|^2≤
        |(S z.1)^2*pn n z-(S z.1)^2*p z|:=by
    filter_upwards [hpn0 n,hp0] with z hn hp
    have hroot:=density_root_distance_power_le (pn n z) (p z) 2 hn hp (by norm_num)
    simp only [Real.rpow_two] at hroot
    calc
      _ = (S z.1)^2 * |(pn n z)^(1/2:ℝ)-(p z)^(1/2:ℝ)|^2 := by
        rw [←mul_sub,abs_mul,mul_pow,sq_abs]
      _ ≤ (S z.1)^2 * |pn n z-p z| := mul_le_mul_of_nonneg_left hroot (sq_nonneg _)
      _ = _ := by rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (S z.1))]
  apply squeeze_zero (fun n=>integral_nonneg (fun z=>sq_nonneg _)) _ hlim
  intro n
  have hleft : Integrable (fun z=>|S z.1*(pn n z)^(1/2:ℝ)-S z.1*(p z)^(1/2:ℝ)|^2)
      (μ.prod ν):=by
    simpa only [Pi.sub_apply, sq_abs] using ((hn n).sub h).integrable_sq
  exact integral_mono_ae hleft ((hni n).sub hi).abs (hb n)

end
end LSV
