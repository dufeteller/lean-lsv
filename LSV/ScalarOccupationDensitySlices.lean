import LSV.ScalarPathOccupation
import LSV.UniformL2MeasureDensity
import Mathlib.Probability.Kernel.Composition.WithDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- A composition-product identity identifies a real-valued s-finite kernel
against a finite kernel almost everywhere. No uniform bound on the first
kernel's masses is required. Its a.e. finiteness follows from the identity. -/
theorem real_kernel_ae_eq_of_compProd_eq
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (κ η : Kernel A ℝ) [IsSFiniteKernel κ] [IsFiniteKernel η]
    (heq : μ ⊗ₘ κ=μ ⊗ₘ η) : κ=ᵐ[μ] η := by
  have hs (s : Set ℝ) (hsm : MeasurableSet s) : ∀ᵐ t ∂μ,κ t s=η t s := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κ.measurable_coe hsm) (η.measurable_coe hsm)
    intro u hu _
    rw [← Measure.compProd_apply_prod hu hsm,heq,Measure.compProd_apply_prod hu hsm]
  have huniv := hs univ MeasurableSet.univ
  have hall : ∀ᵐ t ∂μ,∀ s : Set ℝ,MeasurableSet s → κ t s=η t s := by
    apply MeasurableSpace.ae_induction_on_inter Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat
    · simp
    · simp only [iUnion_singleton_eq_range,mem_range,forall_exists_index,forall_apply_eq_imp_iff]
      exact ae_all_iff.mpr (fun r => hs (Iic (r:ℝ)) measurableSet_Iic)
    · filter_upwards [huniv] with t ht s hsm he
      have hfin : κ t s≠∞ := ne_of_lt ((measure_mono (subset_univ s)).trans_lt (by
        rw [ht]
        exact measure_lt_top (η t) univ))
      rw [measure_compl hsm hfin,he,ht,measure_compl hsm (measure_ne_top (η t) s)]
    · exact ae_of_all _ (fun t f hd hf he => by
        rw [measure_iUnion hd hf,measure_iUnion hd hf]
        exact tsum_congr he)
  filter_upwards [hall] with t ht
  exact Measure.ext (fun s hs => ht s hs)

/-- The density of a scalar occupation measure represents the same curve's
marginals at almost every time. A common exceptional set handles all Borel
spatial sets, rather than a separate null set for every test function. -/
theorem scalarCurveOccupation_density_ae
    (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (g : ℝ × ℝ → ℝ) (hgm : Measurable g)
    (hden : scalarCurveOccupation T q hq=
      ((volume.restrict (Ioc 0 T)).prod volume).withDensity (fun z => ENNReal.ofReal (g z))) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (q t:Measure ℝ)=volume.withDensity (fun x => ENNReal.ofReal (g (t,x))) := by
  let μ := volume.restrict (Ioc 0 T)
  let κ := (Kernel.const ℝ (volume:Measure ℝ)).withDensity
    (fun t x => ENNReal.ofReal (g (t,x)))
  have hm : Measurable (Function.uncurry (fun t x => ENNReal.ofReal (g (t,x)))) := hgm.ennreal_ofReal
  letI : IsSFiniteKernel κ := Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)
  have he : μ ⊗ₘ κ=μ ⊗ₘ narrowContinuousKernel q hq := by
    rw [show μ ⊗ₘ κ=(μ.prod volume).withDensity (fun z => ENNReal.ofReal (g z)) from by
      dsimp only [κ]
      rw [Measure.compProd_withDensity hm,Measure.compProd_const]]
    exact hden.symm
  have hh := real_kernel_ae_eq_of_compProd_eq μ κ (narrowContinuousKernel q hq) he
  filter_upwards [hh] with t ht
  exact ht.symm.trans (Kernel.withDensity_apply _ hm t)

/-- L2 occupation regularity gives L1/L2 densities of the marginals at a.e.
time, with unit mass. No all-times density assertion is used. -/
theorem scalarCurveOccupation_l2_density_slices
    (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (g : ℝ × ℝ → ℝ) (hgm : Measurable g)
    (hg2 : MemLp g 2 ((volume.restrict (Ioc 0 T)).prod volume))
    (hg0 : ∀ᵐ z ∂((volume.restrict (Ioc 0 T)).prod volume),0≤g z)
    (hden : scalarCurveOccupation T q hq=
      ((volume.restrict (Ioc 0 T)).prod volume).withDensity (fun z => ENNReal.ofReal (g z))) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      MemLp (fun x => g (t,x)) 2 volume ∧ Integrable (fun x => g (t,x)) ∧
      (∀ᵐ x ∂volume,0≤g (t,x)) ∧ (∫ x,g (t,x))=1 ∧
      (q t:Measure ℝ)=volume.withDensity (fun x => ENNReal.ofReal (g (t,x))) := by
  have he := scalarCurveOccupation_density_ae T q hq g hgm hden
  have hs := hg2.integrable_sq.prod_right_ae
  have hpos := Measure.ae_ae_of_ae_prod hg0
  filter_upwards [he,hs,hpos] with t ht hti ht0
  have htm : Measurable (fun x => g (t,x)) := hgm.comp (measurable_const.prodMk measurable_id)
  have hi := l2_density_integrable_of_finite_measure (q t:Measure ℝ) volume
    (fun x => g (t,x)) htm ht0 ht
  refine ⟨(memLp_two_iff_integrable_sq htm.aestronglyMeasurable).mpr hti,hi,ht0,?_,ht⟩
  have hmass := integral_weighted_measure (μ:=volume) (fun x => g (t,x)) (fun _ => (1:ℝ))
    htm.aemeasurable ht0
  rw [← ht] at hmass
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using hmass.symm

end
end LSV
