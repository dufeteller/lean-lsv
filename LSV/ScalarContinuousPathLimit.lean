import LSV.ScalarEulerUnitPath
import LSV.ContinuousPathMomentTightness
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Sequences

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fourth increment bounds survive narrow convergence on continuous paths. -/
theorem continuousPath_fourth_moment_limit {T : ℝ}
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ))
    (P_n : ℕ → ProbabilityMeasure C(Icc (0:ℝ) T,ℝ))
    (hp : Tendsto P_n atTop (𝓝 P)) (C : ℝ)
    (hm : ∀ n,∀ s t : Icc (0:ℝ) T,
      (∫⁻ f,ENNReal.ofReal ((f t-f s)^4) ∂(P_n n:Measure C(Icc (0:ℝ) T,ℝ)))≤
        ENNReal.ofReal (C*(t.1-s.1)^2)) :
    ∀ s t : Icc (0:ℝ) T,
      (∫⁻ f,ENNReal.ofReal ((f t-f s)^4) ∂(P:Measure C(Icc (0:ℝ) T,ℝ)))≤
        ENNReal.ofReal (C*(t.1-s.1)^2) := by
  intro s t
  have hl := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ:=(P:Measure C(Icc (0:ℝ) T,ℝ)))
    (μs:=fun n=>(P_n n:Measure C(Icc (0:ℝ) T,ℝ)))
    (f:=fun f=>(f t-f s)^4) (by fun_prop) (fun f=>by positivity)
    (fun G hG=>ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp hG)
  exact hl.trans (liminf_le_of_frequently_le' (Frequently.of_forall (fun n=>hm n s t)))

namespace OriginalLSVCoefficientValues

/-- Tightness is a conclusion for the actual Euler path laws, not an assumption. -/
theorem scalarEulerUnitLaw_isTight (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (μ₀ : ProbabilityMeasure ℝ) :
    IsTightMeasureSet (range (fun n=>(d.scalarEulerUnitLaw hT μ₀ n:Measure C(ScalarUnitTime,ℝ)))) := by
  exact continuousPath_isTight_of_fourth_moment (d.scalarEulerUnitLaw hT μ₀) μ₀
    (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*d.T^2) (by positivity)
    (d.scalarEulerUnitLaw_initial hT μ₀) (d.scalarEulerUnitLaw_fourth_moment hT μ₀)

/-- A limiting probability on continuous paths, extracted from the concrete
Euler laws. This theorem asserts neither an SDE nor a martingale problem. -/
theorem scalarEuler_exists_continuous_path_limit (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P) ∧
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      (∀ s t : Icc (0:ℝ) d.T,
        (∫⁻ f,ENNReal.ofReal ((f t-f s)^4) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
          ENNReal.ofReal (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*(t.1-s.1)^2)) := by
  have ht := d.scalarEulerUnitLaw_isTight hT μ₀
  have ht' : IsTightMeasureSet {ν : Measure C(ScalarUnitTime,ℝ) |
      ∃ p∈range (d.scalarEulerUnitLaw hT μ₀),(p:Measure C(ScalarUnitTime,ℝ))=ν} := by
    convert ht using 1
    ext ν
    simp only [mem_ofPred_eq,mem_range]
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩; exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet (S:=range (d.scalarEulerUnitLaw hT μ₀)) ht'
  obtain ⟨Q,_,σ,hσ,hlim⟩ := hc.tendsto_subseq (fun n=>subset_closure (mem_range_self n))
  let P := Q.map (scalarPathFromUnit d.T hT)
  have hp : Tendsto (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀)
      atTop (𝓝 P) := by
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n=>d.scalarEulerUnitLaw hT μ₀ (σ n)) Q hlim (scalarPathFromUnit_continuous d.T hT)
    simpa only [d.scalarEulerUnitLaw_fromUnit] using hm
  refine ⟨P,σ,hσ,hp,?_,?_⟩
  · have hz := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) P hp
      (f:=fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩) (by fun_prop)
    have he (n : ℕ) : (d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀).map
        (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ :=
      d.scalarEulerContinuousLaw_initial hT.le (σ n+1) (d.scalarEulerMesh (σ n))
        (d.scalarEulerMesh_pos hT (σ n)).ne' μ₀
    simp_rw [he] at hz
    exact tendsto_nhds_unique hz tendsto_const_nhds
  · apply continuousPath_fourth_moment_limit P _ hp
      (48*Real.exp (d.amax/2*(1+Real.sqrt d.T)))
    intro n s t
    exact d.scalarEulerContinuousLaw_fourth_moment (σ n+1) (d.scalarEulerMesh (σ n))
      (d.scalarEulerMesh_pos hT (σ n)) (d.scalarEulerMesh_covers (σ n)).ge μ₀ s t

end OriginalLSVCoefficientValues
end
end LSV
