import LSV.SpatialGaussianLawC1
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

theorem spatialGaussianKernel_joint_continuousOn :
    ContinuousOn (fun w : ℝ×(ℝ×ℝ)=>spatialGaussianKernel w.1 w.2)
      {w : ℝ×(ℝ×ℝ) | 0<w.1} := by
  intro w hw
  apply ContinuousAt.continuousWithinAt
  change 0<w.1 at hw
  unfold spatialGaussianKernel gaussianHeatKernel
  fun_prop (disch:=positivity)

/-- Every compact family of probabilities carries uniformly positive
Gaussian-smoothed mass on each spatial compact set. Neither a moment nor
an original density is needed. -/
theorem spatialGaussianLawDensity_uniform_compact_lower
    (Q : Set (ProbabilityMeasure (ℝ×ℝ))) (hQ : IsCompact Q)
    (lo hi : ℝ) (hlo : 0<lo)
    (S : Set (ℝ×ℝ)) (hS : IsCompact S) :
    ∃c : ℝ,0<c ∧ ∀μ∈Q,∀A∈Icc lo hi,∀z∈S,
      c≤spatialGaussianLawDensity μ A z := by
  have hQc : IsCompact (closure Q):=by simpa only [hQ.isClosed.closure_eq] using hQ
  have ht:=isTightMeasureSet_of_isCompact_closure hQc
  obtain ⟨K,hK,hsmall⟩:=isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (1/2)) (by norm_num)
  let P : Set (ℝ×((ℝ×ℝ)×(ℝ×ℝ))):=Icc lo hi ×ˢ (S ×ˢ K)
  have hP : IsCompact P:=isCompact_Icc.prod (hS.prod hK)
  have hcont : ContinuousOn (fun w : ℝ×((ℝ×ℝ)×(ℝ×ℝ))=>
      spatialGaussianKernel w.1 (w.2.1-w.2.2)) P:=by
    apply spatialGaussianKernel_joint_continuousOn.comp
      ((continuous_fst.prodMk (continuous_snd.fst.sub continuous_snd.snd)).continuousOn)
    intro w hw
    exact hlo.trans_le hw.1.1
  obtain ⟨c,hc,hcb⟩:=hP.exists_forall_le' hcont (fun w hw=>
    spatialGaussianKernel_positive w.1 (hlo.trans_le hw.1.1) (w.2.1-w.2.2))
  refine ⟨c/2,by positivity,?_⟩
  intro μ hμ A hA z hz
  have hmass : (1/2:ℝ)≤(μ : Measure (ℝ×ℝ)).real K:=by
    have hh:=hsmall (μ : Measure (ℝ×ℝ)) ⟨μ,hμ,rfl⟩
    have hreal : (μ : Measure (ℝ×ℝ)).real Kᶜ≤1/2:=by
      exact (ENNReal.toReal_mono (by simp) hh).trans_eq (ENNReal.toReal_ofReal (by norm_num))
    have hadd:=probReal_add_probReal_compl (μ:=(μ : Measure (ℝ×ℝ))) hK.isClosed.measurableSet
    linarith
  have hAi:=hlo.trans_le hA.1
  have hi : Integrable (fun y=>spatialGaussianKernel A (z-y)) (μ : Measure (ℝ×ℝ)):=by
    simpa only [mul_one] using spatialGaussianLawWeight_slice_integrable μ A hAi
      (fun _=>1) (integrable_const 1) z
  have hrestricted : (∫y in K,c ∂(μ : Measure (ℝ×ℝ)))≤
      ∫y in K,spatialGaussianKernel A (z-y) ∂(μ : Measure (ℝ×ℝ)):=by
    apply integral_mono_ae (integrable_const c) hi.integrableOn
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
    exact hcb (A,(z,y)) ⟨hA,hz,hy⟩
  have hwhole := integral_mono_measure (μ:=(μ : Measure (ℝ×ℝ)).restrict K)
    Measure.restrict_le_self (ae_of_all _ (fun y=>(spatialGaussianKernel_positive A hAi (z-y)).le)) hi
  change c/2≤∫y,spatialGaussianKernel A (z-y)*1 ∂(μ : Measure (ℝ×ℝ))
  simp only [mul_one]
  have hconst : (∫y in K,c ∂(μ : Measure (ℝ×ℝ)))=(μ : Measure (ℝ×ℝ)).real K*c:=by simp
  rw [hconst] at hrestricted
  exact (show c/2≤(μ : Measure (ℝ×ℝ)).real K*c by nlinarith).trans (hrestricted.trans hwhole)

end
end LSV
