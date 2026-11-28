import LSV.MartingalePrimitiveProduct
import LSV.ScalarIntegralProductRule

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section

/-- Product rule for the actual Lebesgue primitives of two L1 fields.
No derivative of either field is assumed. -/
theorem setIntegral_primitive_product (g h:ℝ→ℝ) (t:ℝ) (ht:0≤t)
    (hg:IntegrableOn g (Ioc 0 t)) (hh:IntegrableOn h (Ioc 0 t)) :
    (∫s in Ioc 0 t,g s)*(∫s in Ioc 0 t,h s)=
      ∫s in Ioc 0 t,((∫r in Ioc 0 s,g r)*h s+(∫r in Ioc 0 s,h r)*g s) := by
  let m:=fun s=>∫r in 0..s,g r
  let n:=fun s=>∫r in 0..s,h r
  have hiG : IntervalIntegrable g volume 0 t := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hg
  have hiH : IntervalIntegrable h volume 0 t := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hh
  have hp:=scalar_integrated_product_identity m n g h t ht hiG hiH
    (fun s _=>by simp [m]) (fun s _=>by simp [n])
  have hm0:m 0=0 := by simp [m]
  have hn0:n 0=0 := by simp [n]
  rw [hm0,hn0,zero_mul,sub_zero,intervalIntegral.integral_of_le ht] at hp
  calc
    _ = m t*n t := by dsimp [m,n]; rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    _ = _ := hp
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp [m,n]
      rw [intervalIntegral.integral_of_le hs.1.le,intervalIntegral.integral_of_le hs.1.le]
      ring

namespace OriginalLSVCoefficientValues

def progressivePrimitive (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (U:Icc (0:ℝ) d.T→Ω→ℝ) (t:Icc (0:ℝ) d.T) (u:Ω) : ℝ :=
  ∫s in Ioc 0 t.1,d.progressiveRealExtension hT U s u

theorem progressivePrimitive_continuous (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (U:Icc (0:ℝ) d.T→Ω→ℝ) (u:Ω)
    (hi:IntegrableOn (fun s=>d.progressiveRealExtension hT U s u) (Ioc 0 d.T)) :
    Continuous (fun t=>d.progressivePrimitive hT U t u) := by
  have hI : IntervalIntegrable (fun s=>d.progressiveRealExtension hT U s u) volume 0 d.T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hi
  have hc : ContinuousOn (fun t=>∫s in 0..t,d.progressiveRealExtension hT U s u) (Icc 0 d.T) := by
    simpa only [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hI (a:=0) left_mem_uIcc
  convert hc.comp_continuous continuous_subtype_val (fun t=>t.2) using 1
  funext t
  exact (intervalIntegral.integral_of_le t.2.1).symm

theorem progressivePrimitive_product (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (U V:Icc (0:ℝ) d.T→Ω→ℝ) (u:Ω) (t:Icc (0:ℝ) d.T)
    (hU:IntegrableOn (fun s=>d.progressiveRealExtension hT U s u) (Ioc 0 d.T))
    (hV:IntegrableOn (fun s=>d.progressiveRealExtension hT V s u) (Ioc 0 d.T)) :
    d.progressivePrimitive hT U t u*d.progressivePrimitive hT V t u=
      ∫s in Ioc 0 t.1,
        d.progressiveRealExtension hT (d.progressivePrimitive hT U) s u*d.progressiveRealExtension hT V s u+
        d.progressiveRealExtension hT (d.progressivePrimitive hT V) s u*d.progressiveRealExtension hT U s u := by
  have hp:=setIntegral_primitive_product (fun s=>d.progressiveRealExtension hT U s u)
    (fun s=>d.progressiveRealExtension hT V s u) t.1 t.2.1
      (hU.mono_set (Ioc_subset_Ioc le_rfl t.2.2)) (hV.mono_set (Ioc_subset_Ioc le_rfl t.2.2))
  refine hp.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have he: (scalarTimeClamp d.T hT s).1=s := scalarTimeClamp_value d.T hT s ⟨hs.1.le,hs.2.trans t.2.2⟩
  simp only [progressiveRealExtension,progressivePrimitive,he]

/-- The raw product compensation of the two centered coordinates M+A
and N+B, before removing the two finite-variation drifts. -/
def driftAddedRawProduct (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (M N U V c:Icc (0:ℝ) d.T→Ω→ℝ) (t:Icc (0:ℝ) d.T) (u:Ω) : ℝ :=
  (M t u+d.progressivePrimitive hT U t u)*(N t u+d.progressivePrimitive hT V t u)-
    ∫s in Ioc 0 t.1,
      (d.progressiveRealExtension hT M s u+d.progressiveRealExtension hT (d.progressivePrimitive hT U) s u)*
        d.progressiveRealExtension hT V s u+
      (d.progressiveRealExtension hT N s u+d.progressiveRealExtension hT (d.progressivePrimitive hT V) s u)*
        d.progressiveRealExtension hT U s u+d.progressiveRealExtension hT c s u

/-- Subtracting both drift-product martingales leaves exactly the desired
quadratic/cross compensator. The finite-variation product rule is proved
from L1 primitives rather than assumed as a stochastic-calculus identity. -/
theorem driftCorrectedProduct_eq (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (M N U V c:Icc (0:ℝ) d.T→Ω→ℝ) (u:Ω) (t:Icc (0:ℝ) d.T)
    (hM:Continuous (M · u)) (hN:Continuous (N · u))
    (hU:IntegrableOn (fun s=>d.progressiveRealExtension hT U s u) (Ioc 0 d.T))
    (hV:IntegrableOn (fun s=>d.progressiveRealExtension hT V s u) (Ioc 0 d.T))
    (hc:IntegrableOn (fun s=>d.progressiveRealExtension hT c s u) (Ioc 0 d.T)) :
    M t u*N t u-d.progressivePrimitive hT c t u=
      d.driftAddedRawProduct hT M N U V c t u-
        d.martingalePrimitiveProduct hT N U t u-d.martingalePrimitiveProduct hT M V t u := by
  let F:=fun s=>d.progressiveRealExtension hT U s u
  let G:=fun s=>d.progressiveRealExtension hT V s u
  let X:=fun s=>d.progressiveRealExtension hT M s u
  let Y:=fun s=>d.progressiveRealExtension hT N s u
  let A:=fun s=>d.progressiveRealExtension hT (d.progressivePrimitive hT U) s u
  let B:=fun s=>d.progressiveRealExtension hT (d.progressivePrimitive hT V) s u
  let C:=fun s=>d.progressiveRealExtension hT c s u
  have hFt:IntegrableOn F (Ioc 0 t.1) := hU.mono_set (Ioc_subset_Ioc le_rfl t.2.2)
  have hGt:IntegrableOn G (Ioc 0 t.1) := hV.mono_set (Ioc_subset_Ioc le_rfl t.2.2)
  have hCt:IntegrableOn C (Ioc 0 t.1) := hc.mono_set (Ioc_subset_Ioc le_rfl t.2.2)
  have hX:Continuous X := hM.comp (scalarTimeClamp d.T hT).continuous
  have hY:Continuous Y := hN.comp (scalarTimeClamp d.T hT).continuous
  have hA:Continuous A := (d.progressivePrimitive_continuous hT U u hU).comp (scalarTimeClamp d.T hT).continuous
  have hB:Continuous B := (d.progressivePrimitive_continuous hT V u hV).comp (scalarTimeClamp d.T hT).continuous
  have hFY:=hFt.mul_continuousOn_of_subset hY.continuousOn measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hGX:=hGt.mul_continuousOn_of_subset hX.continuousOn measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hAG:=hGt.continuousOn_mul_of_subset hA.continuousOn isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hBF:=hFt.continuousOn_mul_of_subset hB.continuousOn isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hi : (∫s in Ioc 0 t.1,((X s+A s)*G s+(Y s+B s)*F s+C s))=
      (∫s in Ioc 0 t.1,F s*Y s)+(∫s in Ioc 0 t.1,G s*X s)+
        (∫s in Ioc 0 t.1,A s*G s+B s*F s)+(∫s in Ioc 0 t.1,C s) := by
    have he : (fun s=>(X s+A s)*G s+(Y s+B s)*F s+C s)=
        (fun s=>((F s*Y s+G s*X s)+(A s*G s+B s*F s))+C s) := by funext s; ring
    have hi₁ : IntegrableOn (fun s=>F s*Y s+G s*X s) (Ioc 0 t.1) := hFY.add hGX
    have hi₂ : IntegrableOn (fun s=>A s*G s+B s*F s) (Ioc 0 t.1) := hAG.add hBF
    have hi₃ : IntegrableOn (fun s=>(F s*Y s+G s*X s)+(A s*G s+B s*F s)) (Ioc 0 t.1) := hi₁.add hi₂
    rw [he]
    exact (integral_add hi₃ hCt).trans
      (congrArg (fun r:ℝ=>r+(∫s in Ioc 0 t.1,C s))
        ((integral_add hi₁ hi₂).trans
          (congrArg (fun r:ℝ=>r+(∫s in Ioc 0 t.1,A s*G s+B s*F s))
            (integral_add hFY hGX))))
  have hp:=d.progressivePrimitive_product hT U V u t hU hV
  change d.progressivePrimitive hT U t u*d.progressivePrimitive hT V t u=
    ∫s in Ioc 0 t.1,A s*G s+B s*F s at hp
  dsimp only [driftAddedRawProduct,martingalePrimitiveProduct,progressivePrimitive]
  change M t u*N t u-(∫s in Ioc 0 t.1,C s)=
    ((M t u+(∫s in Ioc 0 t.1,F s))*(N t u+(∫s in Ioc 0 t.1,G s))-
      (∫s in Ioc 0 t.1,(X s+A s)*G s+(Y s+B s)*F s+C s))-
      ((∫s in Ioc 0 t.1,F s)*N t u-(∫s in Ioc 0 t.1,F s*Y s))-
      ((∫s in Ioc 0 t.1,G s)*M t u-(∫s in Ioc 0 t.1,G s*X s))
  rw [hi,←hp]
  dsimp only [progressivePrimitive] at *
  change M t u*N t u-(∫s in Ioc 0 t.1,C s)=_
  dsimp only [F,G] at *
  ring

/-- A raw coordinate-product martingale yields the genuine compensator
of the drift-subtracted coordinates. No square or cross compensator of M,N
is assumed: only the raw generator identity is used, together with the
proved drift-product martingales. This is the bounded localized step. -/
theorem driftCorrectedProduct_martingale (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M N:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ) (hN:Martingale N ℱ μ)
    (hMc:∀u,Continuous (M · u)) (hNc:∀u,Continuous (N · u))
    (K:ℝ) (hMb:∀ᵐu∂μ,∀t,‖M t u‖≤K) (hNb:∀ᵐu∂μ,∀t,‖N t u‖≤K)
    (U V c:Icc (0:ℝ) d.T→Ω→ℝ)
    (hU:IsStronglyProgressive ℱ U) (hV:IsStronglyProgressive ℱ V) (hc:IsStronglyProgressive ℱ c)
    (hiU:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ))
    (hiV:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT V w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ))
    (hic:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT c w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ))
    (hR:Martingale (d.driftAddedRawProduct hT M N U V c) ℱ μ) :
    Martingale (fun t u=>M t u*N t u-d.progressivePrimitive hT c t u) ℱ μ := by
  have hNU:=d.martingalePrimitiveProduct_martingale hT μ ℱ N hN hNc K hNb U hU hiU
  have hMV:=d.martingalePrimitiveProduct_martingale hT μ ℱ M hM hMc K hMb V hV hiV
  apply ((hR.sub hNU).sub hMV).congr
    (fun t=>((hM.stronglyAdapted t).mul (hN.stronglyAdapted t)).sub
      (d.progressivePrimitive_adapted hT ℱ c hc t))
  intro t
  filter_upwards [hiU.prod_left_ae,hiV.prod_left_ae,hic.prod_left_ae] with u hu hv hcu
  exact (d.driftCorrectedProduct_eq hT M N U V c u t (hMc u) (hNc u) hu hv hcu).symm

end OriginalLSVCoefficientValues
end
end LSV
