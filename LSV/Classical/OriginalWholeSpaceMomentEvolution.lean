import LSV.Classical.OriginalWholeSpaceFokkerPlanck
import LSV.ContinuousWeakMomentEvolution

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

def lawMoment (φ : ℝ×ℝ→ℝ) (t : ℝ) : ℝ :=
  ∫ z,φ z ∂(C.law t : Measure (ℝ×ℝ))

def generatorMoment (φ : ℝ×ℝ→ℝ) (t : ℝ) : ℝ :=
  ∫ z,d.wholeSpaceWeakGeneratorKernel C.density (fun _=>1) φ (t,z) ∂volume

theorem lawMoment_continuous (φ : ℝ×ℝ→ℝ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Continuous (C.lawMoment φ) := by
  obtain ⟨A,hA⟩:=hφ.bounded_above_of_compact_support hc
  let Φ : (ℝ×ℝ)→ᵇℝ:=BoundedContinuousFunction.ofNormedAddCommGroup φ hφ A hA
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction Φ).comp C.continuous

theorem lawMoment_density (φ : ℝ×ℝ→ℝ) :
    C.lawMoment φ=ᵐ[compactTimeMeasure d.T] (fun t=>∫ z,C.density (t,z)*φ z ∂volume) := by
  filter_upwards [C.density_slices] with t ht
  unfold lawMoment
  rw [ht]
  have hpm : Measurable (fun z : ℝ×ℝ=>C.density (t,z)):=
    C.measurable.comp (measurable_const.prodMk measurable_id)
  exact integral_withDensity_ofReal volume (fun z=>C.density (t,z)) hpm.aemeasurable
    (ae_of_all _ (fun z=>C.nonnegative (t,z))) φ

theorem generatorMoment_integrable (H : WholeSpaceGeneratorFluxes C)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (C.generatorMoment φ) (compactTimeMeasure d.T) :=
  (C.generator_pairing_tendsto H (fun _=>1) continuous_const φ hφ hc).1.integral_prod_left

theorem generatorKernel_time_multiplier (β : ℝ→ℝ) (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) :
    d.wholeSpaceWeakGeneratorKernel C.density β φ w=
      β w.1*d.wholeSpaceWeakGeneratorKernel C.density (fun _=>1) φ w := by
  unfold wholeSpaceWeakGeneratorKernel generatorTestWeights wholeSpaceGeneratorFluxVector
  simp only [Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.sum_univ_zero,add_zero,one_mul]
  ring

/-- Distributional evolution for the same continuous law moments.
Density slices are used only almost everywhere in time. -/
theorem lawMoment_distribution (H : WholeSpaceGeneratorFluxes C)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (α : scalarCompactTests) (hs : tsupport (α : ℝ→ℝ)⊆Ioo 0 d.T) :
    -(∫ t,C.lawMoment φ t*deriv (α : ℝ→ℝ) t)=∫ t,C.generatorMoment φ t*α t := by
  obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport
    α.property.2 α.property.1 (by simp)
  have ht : α d.T=0:=Function.notMem_support.mp (fun hh=>
    (lt_irrefl d.T) (hs (subset_closure hh)).2)
  have h0 : α 0=0:=Function.notMem_support.mp (fun hh=>
    (lt_irrefl (0:ℝ)) (hs (subset_closure hh)).1)
  obtain ⟨hiT,hiG,he⟩:=C.weak_equation H φ hφ hc α (deriv (α : ℝ→ℝ)) K hK
    ((contDiff_infty_iff_deriv.mp α.property.1).2.continuous)
    (fun t=>(α.property.1.differentiable (by simp)).differentiableAt.hasDerivAt) ht
  rw [h0,zero_mul,add_zero] at he
  have htime : (∫ w,deriv (α : ℝ→ℝ) w.1*φ w.2*C.density w
      ∂(compactTimeMeasure d.T).prod volume)=
      ∫ t,C.lawMoment φ t*deriv (α : ℝ→ℝ) t ∂compactTimeMeasure d.T := by
    rw [integral_prod _ hiT]
    apply integral_congr_ae
    filter_upwards [C.lawMoment_density φ] with t ht
    rw [ht]
    simp_rw [show ∀ z,deriv (α : ℝ→ℝ) t*φ z*C.density (t,z)=
      deriv (α : ℝ→ℝ) t*(C.density (t,z)*φ z) by intro z; ring,
      integral_const_mul]
    ring
  have hgen : (∫ w,d.wholeSpaceWeakGeneratorKernel C.density α φ w
      ∂(compactTimeMeasure d.T).prod volume)=
      ∫ t,C.generatorMoment φ t*α t ∂compactTimeMeasure d.T := by
    rw [integral_prod _ hiG]
    congr 1
    funext t
    simp_rw [C.generatorKernel_time_multiplier α φ,integral_const_mul]
    exact mul_comm _ _
  rw [htime,hgen] at he
  have localize (F A : ℝ→ℝ) (hA : Function.support A⊆Icc 0 d.T) :
      (∫ t,F t*A t ∂compactTimeMeasure d.T)=∫ t,F t*A t := by
    change (∫ t in Icc 0 d.T,F t*A t)=_
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hz : A t=0:=Function.notMem_support.mp (fun hh=>ht (hA hh))
    simp [hz]
  have hsα : Function.support (α : ℝ→ℝ)⊆Icc 0 d.T:=
    (subset_tsupport _).trans (hs.trans Ioo_subset_Icc_self)
  have hsd : Function.support (deriv (α : ℝ→ℝ))⊆Icc 0 d.T:=
    support_deriv_subset.trans (hs.trans Ioo_subset_Icc_self)
  rw [localize _ _ hsd,localize _ _ hsα] at he
  linarith

theorem lawMoment_evolution (H : WholeSpaceGeneratorFluxes C)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∀ s∈Ioo 0 d.T,∀ t∈Ioo 0 d.T,s≤t→
      C.lawMoment φ t-C.lawMoment φ s=∫ u in s..t,C.generatorMoment φ u := by
  apply continuous_weak_moment_evolution _ _ 0 d.T hT
    (C.lawMoment_continuous φ hφ.continuous hc)
  · intro u v hu huv hv
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
    have hi : IntegrableOn (C.generatorMoment φ) (Icc 0 d.T) volume:=
      C.generatorMoment_integrable H φ hφ hc
    exact hi.mono_set (fun x hx=>⟨hu.le.trans hx.1,hx.2.trans hv.le⟩)
  · exact C.lawMoment_distribution H φ hφ hc

/-- The original initial law and every terminal time are included. -/
theorem lawMoment_initial_evolution (H : WholeSpaceGeneratorFluxes C)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∀ t∈Icc 0 d.T,(∫ z,φ z ∂(C.law t : Measure (ℝ×ℝ)))-
      (∫ z,φ z ∂(μ₀ : Measure (ℝ×ℝ)))=∫ u in 0..t,C.generatorMoment φ u := by
  have he:=continuous_moment_evolution_initial_trace _ _ d.T hT
    (C.lawMoment_continuous φ hφ.continuous hc)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (C.generatorMoment_integrable H φ hφ hc))
    (C.lawMoment_evolution H φ hφ hc)
  simpa only [lawMoment,C.initial] using he

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
