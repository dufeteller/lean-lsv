import LSV.GaussianKernelConvolution
import LSV.GaussianTimeConvolutionSeries

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A Gaussian spatial majorant multiplied by the normalized fractional
time kernel. The variance scale c is common to all factors. -/
def gaussianSpaceTimeKernel (c α t x : ℝ) : ℝ :=
  gaussianTimeKernel α t*gaussianHeatKernel (c*t) x

theorem gaussianSpaceTimeKernel_pos (c α t x : ℝ) (hc : 0<c) (hα : 0<α) (ht : 0<t) :
    0<gaussianSpaceTimeKernel c α t x :=
  mul_pos (gaussianTimeKernel_pos α t hα ht) (gaussianHeatKernel_pos _ x (mul_pos hc ht))

theorem gaussianSpaceTimeKernel_measurable (c α : ℝ) :
    Measurable (fun z : ℝ × ℝ=>gaussianSpaceTimeKernel c α z.1 z.2) := by
  unfold gaussianSpaceTimeKernel gaussianTimeKernel gaussianHeatKernel
  fun_prop

/-- The spatial integral of two fractional Gaussian factors is explicit. -/
theorem gaussianSpaceTimeKernel_spatial_convolution
    (c α β s t x : ℝ) (hc : 0<c) (hs : 0<s) (ht : 0<t) :
    Integrable (fun z=>gaussianSpaceTimeKernel c α s (x-z)*gaussianSpaceTimeKernel c β t z) ∧
    (∫ z,gaussianSpaceTimeKernel c α s (x-z)*gaussianSpaceTimeKernel c β t z)=
      gaussianTimeKernel α s*gaussianTimeKernel β t*gaussianHeatKernel (c*(s+t)) x := by
  have hG := gaussianHeatKernel_convolution (c*s) (c*t) x (mul_pos hc hs) (mul_pos hc ht)
  have he : (fun z=>gaussianSpaceTimeKernel c α s (x-z)*gaussianSpaceTimeKernel c β t z)=
      (fun z=>(gaussianTimeKernel α s*gaussianTimeKernel β t)*
        (gaussianHeatKernel (c*s) (x-z)*gaussianHeatKernel (c*t) z)) := by
    funext z
    unfold gaussianSpaceTimeKernel
    ring
  rw [he]
  refine ⟨hG.1.const_mul _,?_⟩
  rw [integral_const_mul,hG.2,mul_add]

/-- The full time-space product is integrable, and its convolution adds the
fractional orders exactly. Integrability is derived before any Fubini use. -/
theorem gaussianSpaceTimeKernel_convolution
    (c α β t x : ℝ) (hc : 0<c) (hα : 0<α) (hβ : 0<β) (ht : 0<t) :
    Integrable (fun z : ℝ × ℝ=>gaussianSpaceTimeKernel c α z.1 (x-z.2)*
      gaussianSpaceTimeKernel c β (t-z.1) z.2) ((volume.restrict (Ioc 0 t)).prod volume) ∧
    (∫ s in 0..t,∫ z,gaussianSpaceTimeKernel c α s (x-z)*gaussianSpaceTimeKernel c β (t-s) z)=
      gaussianSpaceTimeKernel c (α+β) t x := by
  let F := fun z : ℝ × ℝ=>gaussianSpaceTimeKernel c α z.1 (x-z.2)*gaussianSpaceTimeKernel c β (t-z.1) z.2
  let G := fun s=>gaussianTimeKernel α s*gaussianTimeKernel β (t-s)*gaussianHeatKernel (c*t) x
  have htc := gaussianTimeKernel_convolution α β t hα hβ ht
  have hGi : IntervalIntegrable G volume 0 t := htc.1.mul_const _
  have hslice (s : ℝ) (hs : s∈Ioo 0 t) : Integrable (fun z=>F (s,z)) ∧ (∫ z,F (s,z))=G s := by
    simpa only [add_sub_cancel] using
      gaussianSpaceTimeKernel_spatial_convolution c α β s (t-s) x hc hs.1 (sub_pos.mpr hs.2)
  have hpos (s z : ℝ) (hs : s∈Ioo 0 t) : 0≤F (s,z) :=
    mul_nonneg (gaussianSpaceTimeKernel_pos c α s (x-z) hc hα hs.1).le
      (gaussianSpaceTimeKernel_pos c β (t-s) z hc hβ (sub_pos.mpr hs.2)).le
  have hF : Integrable F ((volume.restrict (Ioc 0 t)).prod volume) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have hm : Measurable F :=
      ((gaussianSpaceTimeKernel_measurable c α).comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))).mul
        ((gaussianSpaceTimeKernel_measurable c β).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>(hslice s hs).1)
    · have hGio : IntegrableOn G (Ioo 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hGi).mono_set Ioo_subset_Ioc_self
      apply hGio.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simp_rw [Real.norm_eq_abs,abs_of_nonneg (hpos s _ hs)]
      exact (hslice s hs).2.symm
  refine ⟨hF,?_⟩
  have he : (∫ s in 0..t,∫ z,F (s,z))=∫ s in 0..t,G s := by
    apply intervalIntegral.integral_congr_uIoo
    intro s hs
    rw [uIoo_of_le ht.le] at hs
    exact (hslice s hs).2
  change (∫ s in 0..t,∫ z,F (s,z))=_
  rw [he]
  change (∫ s in 0..t,(gaussianTimeKernel α s*gaussianTimeKernel β (t-s))*gaussianHeatKernel (c*t) x)=_
  rw [intervalIntegral.integral_mul_const,htc.2]
  rfl

end
end LSV
