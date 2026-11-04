import LSV.WeakMollification
import LSV.PeriodicSpatialTranslations

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
local instance : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- Lebesgue translation preserves integrability and the scalar integral. -/
theorem global_spatial_translation_integrable (f : ℝ×ℝ→ℝ)
    (hf : Integrable f volume) (v : ℝ×ℝ) :
    Integrable (fun z=>f (z+v)) volume ∧ (∫ z,f (z+v) ∂volume)=∫ z,f z ∂volume := by
  have hmp:=measurePreserving_add_right (volume : Measure (ℝ×ℝ)) v
  have he:=(Homeomorph.addRight v).isClosedEmbedding.measurableEmbedding
  exact ⟨(hmp.integrable_comp_emb he).mpr hf,hmp.integral_comp he f⟩

/-- A global L1 translation bound for a genuinely smooth function. The
segment integral is justified by Fubini and translation invariance. -/
theorem smooth_global_L1_translation (p D : ℝ×ℝ→ℝ) (v : ℝ×ℝ)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hps : ContDiff ℝ ∞ p) (hDs : Continuous D)
    (hd : ∀ z,fderiv ℝ p z v=D z) (h : ℝ) :
    (∫ z,|p (z+h • v)-p z| ∂volume)≤|h| *(∫ z,|D z| ∂volume) := by
  have hpoint (z : ℝ×ℝ) : |p (z+h • v)-p z|≤
      |h| *(∫ s in Icc (0:ℝ) 1,|D (z+(s*h) • v)|) := by
    have hc : Continuous (fun u : ℝ=>D (z+u • v)) :=
      hDs.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hder (u : ℝ) : HasDerivAt (fun a : ℝ=>p (z+a • v)) (D (z+u • v)) u := by
      have hh:=(hps.differentiable (by simp) (z+u • v)).hasFDerivAt.comp_hasDerivAt u
        (((hasDerivAt_id u).smul_const v).const_add z)
      convert hh using 1 <;> simp only [Function.comp_apply,id_eq,one_smul,hd] <;> rfl
    simpa only [zero_smul,add_zero,zero_add] using
      scalar_translation_pointwise (fun u=>p (z+u • v)) (fun u=>D (z+u • v)) hc hder 0 h
  have hfun : Continuous (fun w : ℝ×(ℝ×ℝ)=>|D (w.2+(w.1*h) • v)|) :=
    (hDs.comp (continuous_snd.add ((continuous_fst.mul_const h).smul continuous_const))).abs
  have hiShift (s : ℝ) : Integrable (fun z : ℝ×ℝ=>|D (z+(s*h) • v)|) volume ∧
      (∫ z,|D (z+(s*h) • v)| ∂volume)=∫ z,|D z| ∂volume :=
    global_spatial_translation_integrable (fun z=>|D z|) hD.abs ((s*h) • v)
  have hiProd : Integrable (fun w : ℝ×(ℝ×ℝ)=>|D (w.2+(w.1*h) • v)|)
      ((volume.restrict (Icc (0:ℝ) 1)).prod volume) := by
    apply (integrable_prod_iff hfun.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ (fun s=>(hiShift s).1)
    · have he : (fun s=>∫ z,‖|D (z+(s*h) • v)|‖ ∂volume)=
          (fun _ : ℝ=>∫ z,|D z| ∂volume) := by
        funext s
        simpa only [Real.norm_eq_abs,abs_abs] using (hiShift s).2
      rw [he]
      exact integrable_const _
  have hiLeft : Integrable (fun z=>|p (z+h • v)-p z|) volume :=
    ((global_spatial_translation_integrable p hp (h • v)).1.sub hp).abs
  have hiRight : Integrable (fun z : ℝ×ℝ=>|h| *(∫ s in Icc (0:ℝ) 1,|D (z+(s*h) • v)|)) volume :=
    hiProd.integral_prod_right.const_mul |h|
  have hb:=integral_mono hiLeft hiRight hpoint
  rw [integral_const_mul] at hb
  have he : (∫ z,∫ s in Icc (0:ℝ) 1,|D (z+(s*h) • v)| ∂volume)=
      ∫ z,|D z| ∂volume := by
    rw [←integral_integral_swap hiProd]
    simp_rw [(hiShift _).2]
    simp
  rw [he] at hb
  exact hb

/-- The global translation estimate is derived from distributional
integration by parts and L1 integrability alone. The smooth approximation
and both of its L1 convergences are constructed by the mollifier lemmas. -/
theorem weak_global_L1_translation (p D : ℝ×ℝ→ℝ) (v : ℝ×ℝ)
    (hp : Integrable p volume) (hD : Integrable D volume)
    (hweak : ∀ φ : smoothCompactTests,(∫ z,D z*φ z ∂volume)=
      -(∫ z,p z*smoothTestDerivative v φ z ∂volume)) (h : ℝ) :
    (∫ z,|p (z+h • v)-p z| ∂volume)≤|h| *(∫ z,|D z| ∂volume) := by
  have hkey (n : ℕ) :
      (∫ z,|p (z+h • v)-p z| ∂volume)≤
        2*(∫ z,|lsvMollify n p z-p z| ∂volume)+
          |h| *((∫ z,|lsvMollify n D z-D z| ∂volume)+(∫ z,|D z| ∂volume)) := by
    let q:=lsvMollify n p
    let E:=lsvMollify n D
    have hq : Integrable q volume:=lsvMollify_integrable n p hp
    have hE : Integrable E volume:=lsvMollify_integrable n D hD
    have hqs : ContDiff ℝ ∞ q:=lsvMollify_smooth n p hp
    have hEs : Continuous E:=(lsvMollify_smooth n D hD).continuous
    have hd : ∀ z,fderiv ℝ q z v=E z:=fun z=>weak_derivative_mollify p D hp v hweak n z
    have hbound:=smooth_global_L1_translation q E v hq hE hqs hEs hd h
    have hep : Integrable (fun z=>|q z-p z|) volume:=(hq.sub hp).abs
    have hshift:=global_spatial_translation_integrable (fun z=>|q z-p z|) hep (h • v)
    have hidiff : Integrable (fun z=>|q (z+h • v)-q z|) volume:=
      ((global_spatial_translation_integrable q hq (h • v)).1.sub hq).abs
    have hipdiff : Integrable (fun z=>|p (z+h • v)-p z|) volume:=
      ((global_spatial_translation_integrable p hp (h • v)).1.sub hp).abs
    have htri:=integral_mono hipdiff ((hshift.1.add hidiff).add hep) (fun z=>by
      change |p (z+h • v)-p z|≤|q (z+h • v)-p (z+h • v)|+|q (z+h • v)-q z|+|q z-p z|
      have h1:=abs_sub_le (p (z+h • v)) (q (z+h • v)) (p z)
      have h2:=abs_sub_le (q (z+h • v)) (q z) (p z)
      rw [abs_sub_comm (p (z+h • v)) (q (z+h • v))] at h1
      linarith)
    simp only [Pi.add_apply] at htri
    have hiSum : Integrable (fun z=>|q (z+h • v)-p (z+h • v)|+|q (z+h • v)-q z|) volume:=
      hshift.1.add hidiff
    rw [integral_add hiSum hep,integral_add hshift.1 hidiff,hshift.2] at htri
    have hder:=integral_mono hE.abs ((hE.sub hD).abs.add hD.abs) (fun z=>by
      change |E z|≤|E z-D z|+|D z|
      have hh:=abs_sub_le (E z) (D z) 0
      simpa only [sub_zero] using hh)
    simp only [Pi.add_apply] at hder
    rw [integral_add (hE.sub hD).abs hD.abs] at hder
    simp only [Pi.sub_apply] at hder
    have hh:=mul_le_mul_of_nonneg_left hder (abs_nonneg h)
    change (∫ z,|p (z+h • v)-p z| ∂volume)≤
      2*(∫ z,|q z-p z| ∂volume)+|h| *((∫ z,|E z-D z| ∂volume)+(∫ z,|D z| ∂volume))
    linarith
  have hlim:=((lsvMollify_L1 p hp).const_mul 2).add
    (((lsvMollify_L1 D hD).add_const (∫ z,|D z| ∂volume)).const_mul |h|)
  have hlim' : Tendsto (fun n=>2*(∫ z,|lsvMollify n p z-p z| ∂volume)+
      |h| *((∫ z,|lsvMollify n D z-D z| ∂volume)+(∫ z,|D z| ∂volume))) atTop
      (𝓝 (|h| *(∫ z,|D z| ∂volume))) := by
    simpa only [mul_zero,zero_add] using hlim
  exact ge_of_tendsto hlim' (Eventually.of_forall hkey)

/-- The two coordinate estimates combine into the usual spatial L1
translation modulus, for the same weak function and its two derivatives. -/
theorem weak_global_L1_translation_two_coordinates
    (p Dx Dy : ℝ×ℝ→ℝ) (hp : Integrable p volume)
    (hDx : Integrable Dx volume) (hDy : Integrable Dy volume)
    (hx : ∀ φ : smoothCompactTests,(∫ z,Dx z*φ z ∂volume)=
      -(∫ z,p z*smoothTestDerivative (1,0) φ z ∂volume))
    (hy : ∀ φ : smoothCompactTests,(∫ z,Dy z*φ z ∂volume)=
      -(∫ z,p z*smoothTestDerivative (0,1) φ z ∂volume)) (v : ℝ×ℝ) :
    (∫ z,|p (z+v)-p z| ∂volume)≤
      |v.1| *(∫ z,|Dx z| ∂volume)+|v.2| *(∫ z,|Dy z| ∂volume) := by
  let a : ℝ×ℝ:=v.1 • (1,0)
  let b : ℝ×ℝ:=v.2 • (0,1)
  have hab : a+b=v := by ext <;> simp [a,b]
  have hxb:=weak_global_L1_translation p Dx (1,0) hp hDx hx v.1
  have hyb:=weak_global_L1_translation p Dy (0,1) hp hDy hy v.2
  have hiA : Integrable (fun z=>|p (z+a)-p z|) volume:=
    ((global_spatial_translation_integrable p hp a).1.sub hp).abs
  have hiB : Integrable (fun z=>|p (z+b)-p z|) volume:=
    ((global_spatial_translation_integrable p hp b).1.sub hp).abs
  have ht:=global_spatial_translation_integrable (fun z=>|p (z+b)-p z|) hiB a
  have hiV : Integrable (fun z=>|p (z+v)-p z|) volume:=
    ((global_spatial_translation_integrable p hp v).1.sub hp).abs
  have htri:=integral_mono hiV (ht.1.add hiA) (fun z=>by
    change |p (z+v)-p z|≤|p ((z+a)+b)-p (z+a)|+|p (z+a)-p z|
    rw [add_assoc,hab]
    exact abs_sub_le (p (z+v)) (p (z+a)) (p z))
  simp only [Pi.add_apply] at htri
  rw [integral_add ht.1 hiA,ht.2] at htri
  change (∫ z,|p (z+a)-p z| ∂volume)≤|v.1| *(∫ z,|Dx z| ∂volume) at hxb
  change (∫ z,|p (z+b)-p z| ∂volume)≤|v.2| *(∫ z,|Dy z| ∂volume) at hyb
  linarith

end
end LSV
