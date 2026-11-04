import LSV.SpatialGaussianProbabilityCurve
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
attribute [local irreducible] spatialGaussianSmoothedLaw

theorem spatialGaussianSmoothedCurve_joint_continuous
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q) :
    Continuous (fun w : ℝ×ℝ=>spatialGaussianSmoothedLaw (q w.2) (w.1*(1+w.2))) := by
  have hm : Continuous (fun w : ℝ×ℝ=>(q w.2,w.1*(1+w.2))) :=
    (hq.comp continuous_snd).prodMk
      (continuous_fst.mul (continuous_const.add continuous_snd))
  have hh:=spatialGaussianSmoothedLaw_joint_continuous.comp hm
  exact hh

/-- Joint continuity gives uniform convergence on each compact time interval
against every bounded continuous test, without a moment assumption. -/
theorem spatialGaussianSmoothedCurve_uniform_test_convergence
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (T : ℝ) (φ : (ℝ×ℝ) →ᵇ ℝ) :
    TendstoUniformly
      (fun ε (t : Icc (0:ℝ) T)=>∫z,φ z
        ∂(spatialGaussianSmoothedLaw (q t) (ε*(1+t)) : Measure (ℝ×ℝ)))
      (fun t=>∫z,φ z ∂(q t : Measure (ℝ×ℝ))) (𝓝 0) := by
  let F : ℝ→Icc (0:ℝ) T→ℝ:=fun ε t=>∫z,φ z
    ∂(spatialGaussianSmoothedLaw (q t) (ε*(1+t)) : Measure (ℝ×ℝ))
  have hF : Continuous (Function.uncurry F):=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ |>.comp
      ((spatialGaussianSmoothedCurve_joint_continuous q hq).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hh:=Continuous.tendstoUniformly F hF 0
  simpa only [F,zero_mul,spatialGaussianSmoothedLaw_zero] using hh

theorem spatialGaussianSmoothedCurve_compact_family
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q) (T E : ℝ) :
    IsCompact ((fun w : ℝ×ℝ=>spatialGaussianSmoothedLaw (q w.2) (w.1*(1+w.2))) ''
      (Icc 0 E ×ˢ Icc 0 T)) :=
  (isCompact_Icc.prod isCompact_Icc).image (spatialGaussianSmoothedCurve_joint_continuous q hq)

theorem spatialGaussianSmoothedCurve_uniform_tightness
    (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q) (T E : ℝ) :
    IsTightMeasureSet {μ : Measure (ℝ×ℝ) | ∃ε∈Icc 0 E,∃t∈Icc 0 T,
      μ=(spatialGaussianSmoothedLaw (q t) (ε*(1+t)) : Measure (ℝ×ℝ))} := by
  let Q : Set (ProbabilityMeasure (ℝ×ℝ)):=
    (fun w : ℝ×ℝ=>spatialGaussianSmoothedLaw (q w.2) (w.1*(1+w.2))) ''
      (Icc 0 E ×ˢ Icc 0 T)
  have hc : IsCompact Q:=spatialGaussianSmoothedCurve_compact_family q hq T E
  have hh:=isTightMeasureSet_of_isCompact_closure
    (show IsCompact (closure Q) by simpa only [hc.isClosed.closure_eq] using hc)
  convert hh using 1
  ext μ
  constructor
  · rintro ⟨ε,hε,t,ht,rfl⟩
    exact ⟨spatialGaussianSmoothedLaw (q t) (ε*(1+t)),⟨(ε,t),⟨hε,ht⟩,rfl⟩,rfl⟩
  · rintro ⟨ν,⟨⟨ε,t⟩,⟨hε,ht⟩,rfl⟩,rfl⟩
    exact ⟨ε,hε,t,ht,rfl⟩

end
end LSV
