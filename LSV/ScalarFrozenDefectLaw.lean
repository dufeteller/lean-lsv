import LSV.ScalarProbabilityKernelPairing
import LSV.ScalarTerminalFrozenApproximation
import LSV.ScalarVolterraUniqueness

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarTerminalDefectLaw (q : ℝ → ProbabilityMeasure ℝ)
    (a : ℝ × ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ x,scalarTerminalDefect a z.1 t x z.2 ∂(q z.1:Measure ℝ)

theorem scalarTerminalDefectLaw_measurable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (t : ℝ) :
    Measurable (scalarTerminalDefectLaw q a t) := by
  let G := fun z : (ℝ × ℝ) × ℝ=>scalarTerminalDefect a z.1.1 t z.2 z.1.2
  have hm : Measurable G := (scalarTerminalDefect_joint_measurable a ha).comp
    ((measurable_fst.fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_fst.snd))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ:=narrowContinuousKernel (fun z : ℝ × ℝ=>q z.1) (hq.comp continuous_fst))).measurable

/-- The true defect, integrated against any probability curve, has an
integrable time singularity. No density of the curve is used. -/
theorem scalarTerminalDefectLaw_integrable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (t lo hi : ℝ)
    (ht : 0<t) (hlo : 0<lo)
    (hb : ∀ s∈Icc 0 t,∀ x,lo≤a (s,x) ∧ a (s,x)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun x=>a (s,x))) :
    Integrable (scalarTerminalDefectLaw q a t) ((volume.restrict (Ioc 0 t)).prod volume) := by
  let C := (K:ℝ)/2*scalarFrozenDefectConstant lo hi t
  have hm := scalarTerminalDefectLaw_measurable q hq a ha t
  have hsec (s : ℝ) (hs : s∈Ioo 0 t) (hKs : LipschitzWith K (fun x=>a (s,x))) :
      Integrable (fun y=>scalarTerminalDefectLaw q a t (s,y)) ∧
      (∫ y,|scalarTerminalDefectLaw q a t (s,y)|)≤C/Real.sqrt (t-s) := by
    let H := fun z : ℝ × ℝ=>scalarTerminalDefect a s t z.1 z.2
    have hH : Measurable H := (scalarTerminalDefect_joint_measurable a ha).comp
      ((measurable_const.prodMk measurable_const).prodMk measurable_id)
    have hb' : ∀ u∈Icc s t,∀ x,lo≤a (u,x) ∧ a (u,x)≤hi :=
      fun u hu=>hb u ⟨hs.1.le.trans hu.1,hu.2⟩
    have hbound (x) := scalarTerminalDefect_integrable_L1_bound a ha s t x lo hi t hs.2 hlo
      (by linarith [hs.1]) hb' K hKs
    exact scalar_probability_kernel_marginal_L1 (q s) H hH _
      (fun x=>(hbound x).1) (fun x=>(hbound x).2)
  rw [← restrict_Ioo_eq_restrict_Ioc]
  have hK' := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hK
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,hK'] with s hs hKs
    exact (hsec s hs hKs).1
  · have hgi : IntegrableOn (fun s=>C*(t-s)^(-(1/2:ℝ))) (Ioo 0 t) :=
      (((half_power_kernel_intervalIntegrable 0 t).const_mul C).1).mono_set Ioo_subset_Ioc_self
    apply hgi.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hK'] with s hs hKs
    rw [Real.norm_of_nonneg (integral_nonneg (fun y=>norm_nonneg _))]
    have he : C/Real.sqrt (t-s)=C*(t-s)^(-(1/2:ℝ)) := by
      rw [Real.rpow_neg (sub_nonneg.mpr hs.2.le),← Real.sqrt_eq_rpow,div_eq_mul_inv]
    exact he ▸ (hsec s hs hKs).2

/-- A bounded terminal test can be integrated against the true time-space
defect, including at its integrable singular endpoint. -/
theorem scalarTerminalDefectLaw_bounded_integrable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (t lo hi : ℝ)
    (ht : 0<t) (hlo : 0<lo)
    (hb : ∀ s∈Icc 0 t,∀ x,lo≤a (s,x) ∧ a (s,x)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun x=>a (s,x)))
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hfb : ∀ y,|f y|≤B) :
    Integrable (fun z : ℝ × ℝ=>f z.2*scalarTerminalDefectLaw q a t z)
      ((volume.restrict (Ioc 0 t)).prod volume) :=
  (scalarTerminalDefectLaw_integrable q hq a ha t lo hi ht hlo hb K hK).bdd_mul
    (hf.comp measurable_snd).aestronglyMeasurable (ae_of_all _ (fun z=>hfb z.2))

/-- Source/terminal Fubini holds for almost every time of the original
coefficient, including when its spatial representative is exceptional. -/
theorem scalarTerminalDefectLaw_bounded_pairing_swap_ae
    (q : ℝ → ProbabilityMeasure ℝ)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (t lo hi : ℝ)
    (hlo : 0<lo)
    (hb : ∀ s∈Icc 0 t,∀ x,lo≤a (s,x) ∧ a (s,x)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ s ∂volume.restrict (Icc 0 t),LipschitzWith K (fun x=>a (s,x)))
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hfb : ∀ y,|f y|≤B) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      (∫ y,f y*scalarTerminalDefectLaw q a t (s,y))=
        ∫ x,(∫ y,f y*scalarTerminalDefect a s t x y) ∂(q s:Measure ℝ) := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  have hK' := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hK
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hK'] with s hs hKs
  let H := fun z : ℝ × ℝ=>scalarTerminalDefect a s t z.1 z.2
  have hH : Measurable H := (scalarTerminalDefect_joint_measurable a ha).comp
    ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  have hb' : ∀ u∈Icc s t,∀ x,lo≤a (u,x) ∧ a (u,x)≤hi :=
    fun u hu=>hb u ⟨hs.1.le.trans hu.1,hu.2⟩
  have hbound (x) := scalarTerminalDefect_integrable_L1_bound a ha s t x lo hi t hs.2 hlo
    (by linarith [hs.1]) hb' K hKs
  exact scalar_probability_kernel_bounded_pairing (q s) H hH _
    (fun x=>(hbound x).1) (fun x=>(hbound x).2) f hf B hfb

end
end LSV
