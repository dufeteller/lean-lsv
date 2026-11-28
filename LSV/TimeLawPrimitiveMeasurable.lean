import LSV.DriftCorrectedProductAlgebra

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Joint Borel measurability of a Lebesgue time primitive, including
exceptional paths on which the integrand need not be integrable. -/
theorem timeLawPrimitive_joint_measurable {Ω:Type*} [MeasurableSpace Ω]
    (F:ℝ×Ω→ℝ) (hF:Measurable F) :
    Measurable (fun w:ℝ×Ω=>∫r in Ioc 0 w.1,F (r,w.2)) := by
  let E: Set (ℝ×(ℝ×Ω)) := {w | 0<w.1 ∧ w.1≤w.2.1}
  have hE:MeasurableSet E := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_snd.fst)
  let G:=E.indicator (fun w:ℝ×(ℝ×Ω)=>F (w.1,w.2.2))
  have hG:Measurable G := (hF.comp (measurable_fst.prodMk measurable_snd.snd)).indicator hE
  have hm := (hG.stronglyMeasurable.integral_prod_left' (μ:=volume)).measurable
  convert hm using 1
  funext w
  have he : (fun r=>G (r,w))=(Ioc 0 w.1).indicator (fun r=>F (r,w.2)) := by
    funext r
    rfl
  rw [he,integral_indicator measurableSet_Ioc]

namespace OriginalLSVCoefficientValues

theorem progressivePrimitive_joint_measurable (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (U:Icc (0:ℝ) d.T→Ω→ℝ)
    (hm:Measurable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)) :
    Measurable (fun w:Icc (0:ℝ) d.T×Ω=>d.progressivePrimitive hT U w.1 w.2) :=
  (timeLawPrimitive_joint_measurable _ hm).comp (measurable_fst.subtype_val.prodMk measurable_snd)

/-- The raw drift-added product is Borel from the same coefficient data.
This will identify its stopped martingale version without imposing any
continuity on exceptional time primitives. -/
theorem driftAddedRawProduct_measurable (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (M N U V c:Icc (0:ℝ) d.T→Ω→ℝ)
    (hM:Measurable (fun w:ℝ×Ω=>d.progressiveRealExtension hT M w.1 w.2))
    (hN:Measurable (fun w:ℝ×Ω=>d.progressiveRealExtension hT N w.1 w.2))
    (hU:Measurable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2))
    (hV:Measurable (fun w:ℝ×Ω=>d.progressiveRealExtension hT V w.1 w.2))
    (hc:Measurable (fun w:ℝ×Ω=>d.progressiveRealExtension hT c w.1 w.2))
    (hMt:∀t,Measurable (M t)) (hNt:∀t,Measurable (N t)) (t:Icc (0:ℝ) d.T) :
    Measurable (d.driftAddedRawProduct hT M N U V c t) := by
  have hAU:=timeLawPrimitive_joint_measurable _ hU
  have hAV:=timeLawPrimitive_joint_measurable _ hV
  have hmap:Measurable (fun w:ℝ×Ω=>((scalarTimeClamp d.T hT w.1).1,w.2)) :=
    ((scalarTimeClamp d.T hT).measurable.subtype_val.comp measurable_fst).prodMk measurable_snd
  have hA:Measurable (fun w:ℝ×Ω=>d.progressiveRealExtension hT (d.progressivePrimitive hT U) w.1 w.2) :=
    hAU.comp hmap
  have hB:Measurable (fun w:ℝ×Ω=>d.progressiveRealExtension hT (d.progressivePrimitive hT V) w.1 w.2) :=
    hAV.comp hmap
  have hG:=(((hM.add hA).mul hV).add ((hN.add hB).mul hU)).add hc
  have hP:Measurable (fun u=>∫s in Ioc 0 t.1,
      (d.progressiveRealExtension hT M s u+d.progressiveRealExtension hT (d.progressivePrimitive hT U) s u)*
        d.progressiveRealExtension hT V s u+
      (d.progressiveRealExtension hT N s u+d.progressiveRealExtension hT (d.progressivePrimitive hT V) s u)*
        d.progressiveRealExtension hT U s u+d.progressiveRealExtension hT c s u) :=
    hG.stronglyMeasurable.integral_prod_left'.measurable
  exact (((hMt t).add (hAU.comp (measurable_const.prodMk measurable_id))).mul
    ((hNt t).add (hAV.comp (measurable_const.prodMk measurable_id)))).sub hP

end OriginalLSVCoefficientValues
end
end LSV
