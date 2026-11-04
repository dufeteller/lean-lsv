import LSV.GaussianParametrixMajorants

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Coordinates are ((initial time, final time), (initial price, final price)). -/
abbrev SignedParabolicKernel := (ℝ × ℝ) × (ℝ × ℝ) → ℝ

/-- The actual signed time-space convolution. -/
def signedParabolicConvolution (K H : SignedParabolicKernel) : SignedParabolicKernel :=
  fun q=>∫ u in q.1.1..q.1.2,∫ z,K ((q.1.1,u),(q.2.1,z))*H ((u,q.1.2),(z,q.2.2))

/-- Joint measurability is preserved by actual signed convolution, even
before integrability has been proved. This uses the Bochner integral and
the two measurable interval indicators in the oriented time integral. -/
theorem signedParabolicConvolution_measurable
    (K H : SignedParabolicKernel) (hK : Measurable K) (hH : Measurable H) :
    Measurable (signedParabolicConvolution K H) := by
  let f := fun p : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ=>
    K ((p.1.1.1.1,p.1.2),(p.1.1.2.1,p.2))*H ((p.1.2,p.1.1.1.2),(p.2,p.1.1.2.2))
  have hf : Measurable f := (hK.comp (by fun_prop)).mul (hH.comp (by fun_prop))
  let g := fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ=>∫ z,f (p,z)
  have hg : Measurable g := hf.stronglyMeasurable.integral_prod_right'.measurable
  let gp := fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ=>
    if p.1.1.1<p.2 ∧ p.2≤p.1.1.2 then g p else 0
  let gm := fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ=>
    if p.1.1.2<p.2 ∧ p.2≤p.1.1.1 then g p else 0
  have hgp : Measurable gp := hg.ite
    ((measurableSet_lt (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop))) measurable_const
  have hgm : Measurable gm := hg.ite
    ((measurableSet_lt (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop))) measurable_const
  have hh : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ)=>(∫ u,gp (q,u))-(∫ u,gm (q,u))) :=
    hgp.stronglyMeasurable.integral_prod_right'.measurable.sub
      hgm.stronglyMeasurable.integral_prod_right'.measurable
  convert hh using 1
  funext q
  change (∫ u in q.1.1..q.1.2,g (q,u))=(∫ u,gp (q,u))-(∫ u,gm (q,u))
  rw [intervalIntegral]
  congr 1
  · rw [← integral_indicator measurableSet_Ioc]
    congr 1
    funext u
    simp [gp,Set.indicator,mem_Ioc]
  · rw [← integral_indicator measurableSet_Ioc]
    congr 1
    funext u
    simp [gm,Set.indicator,mem_Ioc]

/-- Gaussian upper bound on the time triangle of a finite horizon. -/
def HasGaussianKernelBound (K : SignedParabolicKernel) (T c α A : ℝ) : Prop :=
  ∀ s t : ℝ,0≤s → s<t → t≤T → ∀ x y : ℝ,
    |K ((s,t),(x,y))|≤A*gaussianSpaceTimeKernel c α (t-s) (x-y)

/-- Integrability and the Gaussian convolution bound are derived from
bounds on the two kernels. No norm or integrability of their product is
assumed. Both the time and spatial translations are measure preserving. -/
theorem signedParabolicConvolution_bound
    (K H : SignedParabolicKernel) (hK : Measurable K) (hH : Measurable H)
    (T c α β A B : ℝ) (hc : 0<c) (hα : 0<α) (hβ : 0<β) (hA : 0≤A) (hB : 0≤B)
    (hKb : HasGaussianKernelBound K T c α A) (hHb : HasGaussianKernelBound H T c β B)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Integrable (fun z : ℝ × ℝ=>K ((s,z.1),(x,z.2))*H ((z.1,t),(z.2,y)))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    |signedParabolicConvolution K H ((s,t),(x,y))|≤
      (A*B)*gaussianSpaceTimeKernel c (α+β) (t-s) (x-y) := by
  let f := fun z : ℝ × ℝ=>K ((s,z.1+s),(x,z.2+y))
  let g := fun z : ℝ × ℝ=>H ((z.1+s,t),(z.2+y,y))
  have hfm : Measurable f := hK.comp (by fun_prop)
  have hgm : Measurable g := hH.comp (by fun_prop)
  have hfb : ∀ u∈Ioo 0 (t-s),∀ z,|f (u,z)|≤A*gaussianSpaceTimeKernel c α u ((x-y)-z) := by
    intro u hu z
    have hh := hKb s (u+s) hs (by linarith [hu.1]) (by linarith [hu.2]) x (z+y)
    convert hh using 1 <;> congr 1 <;> ring
  have hgb : ∀ u∈Ioo 0 (t-s),∀ z,|g (u,z)|≤B*gaussianSpaceTimeKernel c β ((t-s)-u) z := by
    intro u hu z
    have hh := hHb (u+s) t (by linarith [hu.1]) (by linarith [hu.2]) ht (z+y) y
    convert hh using 1 <;> congr 1 <;> ring
  have hbound := gaussianSpaceTimeKernel_convolution_bound f g hfm hgm c α β (t-s) (x-y) A B
    hc hα hβ (sub_pos.mpr hst) hA hB hfb hgb
  have hmp : MeasurePreserving (fun z : ℝ × ℝ=>(z.1+s,z.2+y))
      ((volume.restrict (Ioc 0 (t-s))).prod volume) ((volume.restrict (Ioc s t)).prod volume) := by
    have htime := (measurePreserving_add_right volume s).restrict_preimage (s:=Ioc s t) measurableSet_Ioc
    have he : (fun u : ℝ=>u+s) ⁻¹' Ioc s t=Ioc 0 (t-s) := by
      ext u
      simp only [mem_preimage,mem_Ioc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [he] at htime
    exact htime.prod (measurePreserving_add_right volume y)
  have hprod : Measurable (fun z : ℝ × ℝ=>K ((s,z.1),(x,z.2))*H ((z.1,t),(z.2,y))) :=
    (hK.comp (by fun_prop)).mul (hH.comp (by fun_prop))
  refine ⟨(hmp.integrable_comp hprod.aestronglyMeasurable).mp hbound.1,?_⟩
  have hi (u : ℝ) : (∫ z,f (u,z)*g (u,z))=∫ z,K ((s,u+s),(x,z))*H ((u+s,t),(z,y)) :=
    integral_add_right_eq_self (fun z=>K ((s,u+s),(x,z))*H ((u+s,t),(z,y))) y
  have hh := hbound.2
  simp_rw [hi] at hh
  rw [intervalIntegral.integral_comp_add_right
    (fun u=>∫ z,K ((s,u),(x,z))*H ((u,t),(z,y))) s,zero_add,sub_add_cancel] at hh
  exact hh

end
end LSV
