import LSV.SpatialGaussianLawL1
import LSV.SpatialGaussianVariableSmoothing

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- The L1 contraction integrates over the actual occupation law, with a
merely measurable positive variance. Integrability of the smoothed flux is
a conclusion; no bound on its time slices is assumed. -/
theorem spatialGaussianLawWeight_integrable_occupation_norm_le
    (ν:Measure ℝ) [SFinite ν]
    (q:ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq:Continuous q)
    (V:ℝ→ℝ) (hV:Measurable V) (hVp:∀ᵐt∂ν,0<V t)
    (f:ℝ×(ℝ×ℝ)→ℝ) (hfm:Measurable f)
    (hf:Integrable f (ν⊗ₘ narrowContinuousKernel q hq)) :
    let G:=fun w:ℝ×(ℝ×ℝ)=>spatialGaussianLawWeight (q w.1) (V w.1) (fun y=>f (w.1,y)) w.2
    Integrable G (ν.prod volume) ∧
      (∫w,‖G w‖ ∂ν.prod volume)≤∫w,‖f w‖ ∂(ν⊗ₘ narrowContinuousKernel q hq) := by
  let G:=fun w:ℝ×(ℝ×ℝ)=>spatialGaussianLawWeight (q w.1) (V w.1) (fun y=>f (w.1,y)) w.2
  have hGm:Measurable G:=spatialGaussianLawWeight_variable_measurable q hq V hV f hfm
  obtain ⟨hfs,hfi⟩:=(Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf
  have hGiBound:∀ᵐt∂ν,Integrable (fun z=>G (t,z)) volume ∧
      (∫z,‖G (t,z)‖)≤∫y,‖f (t,y)‖ ∂(q t:Measure (ℝ×ℝ)) := by
    filter_upwards [hfs,hVp] with t ht hp
    exact spatialGaussianLawWeight_integrable_norm_le (q t) (V t) hp (fun y=>f (t,y)) ht
  have hGti:Integrable (fun t=>∫z,‖G (t,z)‖) ν := by
    apply hfi.mono' hGm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    filter_upwards [hGiBound] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
    exact ht.2
  have hGi:Integrable G (ν.prod volume):=
    (integrable_prod_iff hGm.aestronglyMeasurable).mpr ⟨hGiBound.mono (fun _ h=>h.1),hGti⟩
  refine ⟨hGi,?_⟩
  rw [integral_prod _ hGi.norm,Measure.integral_compProd hf.norm]
  exact integral_mono_ae hGti hfi (hGiBound.mono (fun _ h=>h.2))

end
end LSV
