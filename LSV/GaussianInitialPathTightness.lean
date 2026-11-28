import LSV.SpatialGaussianNarrowApproximation
import LSV.ScalarFiniteHorizonTightness

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Initial Gaussian smoothing preserves uniform tightness without any
moment assumption on the original price or even on the original joint law. -/
theorem spatialGaussian_initial_laws_isTight {ι : Type*}
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (ε : ι→ℝ) (hε : ∀i,0≤ε i) (hε₁ : ∀i,ε i≤1) :
    IsTightMeasureSet (range (fun i=>(spatialGaussianSmoothedLaw μ₀ (ε i):Measure (ℝ×ℝ)))) := by
  apply (spatialGaussianSmoothedCurve_uniform_tightness (fun _=>μ₀) continuous_const 0 1).subset
  rintro ν ⟨i,rfl⟩
  exact ⟨ε i,⟨hε i,hε₁ i⟩,0,⟨le_rfl,le_rfl⟩,by simp⟩

/-- The constant initial paths of the actual approximating laws form a
tight family. Only the already specified initial marginal is required. -/
theorem spatialGaussian_initial_constant_paths_isTight {ι : Type*}
    (T : ℝ) (hT : 0≤T) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (ε : ι→ℝ) (hε : ∀i,0≤ε i) (hε₁ : ∀i,ε i≤1)
    (P : ι→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hi : ∀i,(P i).map (fun u=>u ⟨0,⟨le_rfl,hT⟩⟩)=spatialGaussianSmoothedLaw μ₀ (ε i)) :
    IsTightMeasureSet (range (fun i=>(P i:Measure C(Icc (0:ℝ) T,ℝ×ℝ)).map
      (fun u=>ContinuousMap.const (Icc (0:ℝ) T) (u ⟨0,⟨le_rfl,hT⟩⟩)))) := by
  have hc : Continuous (fun z:ℝ×ℝ=>ContinuousMap.const (Icc (0:ℝ) T) z) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    fun_prop
  have ht := (spatialGaussian_initial_laws_isTight μ₀ ε hε hε₁).map hc
  have he : Measure.map (fun z:ℝ×ℝ=>ContinuousMap.const (Icc (0:ℝ) T) z) ''
      range (fun i=>(spatialGaussianSmoothedLaw μ₀ (ε i):Measure (ℝ×ℝ))) =
      range (fun i=>(P i:Measure C(Icc (0:ℝ) T,ℝ×ℝ)).map
        (fun u=>ContinuousMap.const (Icc (0:ℝ) T) (u ⟨0,⟨le_rfl,hT⟩⟩))) := by
    rw [←range_comp]
    congr 1
    funext i
    change (spatialGaussianSmoothedLaw μ₀ (ε i):Measure (ℝ×ℝ)).map
      (fun z=>ContinuousMap.const (Icc (0:ℝ) T) z)=_
    rw [←show ((P i:Measure C(Icc (0:ℝ) T,ℝ×ℝ)).map (fun u=>u ⟨0,⟨le_rfl,hT⟩⟩))=
      (spatialGaussianSmoothedLaw μ₀ (ε i):Measure (ℝ×ℝ)) from
        congrArg (fun ν:ProbabilityMeasure (ℝ×ℝ)=>(ν:Measure (ℝ×ℝ))) (hi i)]
    exact Measure.map_map hc.measurable (ContinuousMap.measurable_eval _)
  exact he ▸ ht

end
end LSV
