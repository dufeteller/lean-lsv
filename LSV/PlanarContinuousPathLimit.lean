import LSV.PlanarGaussianPathEuler
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Sequences

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- Coordinate fourth increment bounds persist under narrow convergence
of actual planar path probabilities. -/
theorem planarContinuousPath_fourth_moment_limit {T : ℝ}
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (P_n : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hp : Tendsto P_n atTop (𝓝 P)) (C : ℝ) (v : ℝ×ℝ)
    (hm : ∀n,∀s t : Icc (0:ℝ) T,
      (∫⁻f,ENNReal.ofReal (((v.1*(f t).1+v.2*(f t).2)-
        (v.1*(f s).1+v.2*(f s).2))^4)
        ∂(P_n n : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2)) :
    ∀s t : Icc (0:ℝ) T,
      (∫⁻f,ENNReal.ofReal (((v.1*(f t).1+v.2*(f t).2)-
        (v.1*(f s).1+v.2*(f s).2))^4)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2) := by
  intro s t
  have hl:=lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ:=(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))
    (μs:=fun n=>(P_n n : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))
    (f:=fun f=>((v.1*(f t).1+v.2*(f t).2)-(v.1*(f s).1+v.2*(f s).2))^4)
    (by fun_prop) (fun f=>by positivity)
    (fun G hG=>ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp hG)
  exact hl.trans (liminf_le_of_frequently_le' (Frequently.of_forall (fun n=>hm n s t)))

/-- A concrete positive mesh covering exactly the time interval. -/
def planarEulerMesh (T : ℝ) (n : ℕ) : ℝ := T/(n+1:ℕ)

theorem planarEulerMesh_tendsto_zero (T : ℝ) : Tendsto (planarEulerMesh T) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)

theorem planarEulerMesh_pos (T : ℝ) (hT : 0<T) (n : ℕ) : 0<planarEulerMesh T n :=
  div_pos hT (by positivity)

theorem planarEulerMesh_covers (T : ℝ) (n : ℕ) : (n+1:ℕ)*planarEulerMesh T n=T := by
  dsimp [planarEulerMesh]
  field_simp

namespace PlanarCoefficientField

/-- A genuine probability on continuous paths is extracted from the
concrete Gaussian Euler laws. The same probability has initial law μ₀ and
the uniform coordinate increment budgets. Identifying its martingale
problem is a subsequent step, not assumed in this construction. -/
theorem euler_exists_continuous_path_limit (d : PlanarCoefficientField)
    (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K) (hT : 0<T)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) :
    ∃P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ),∃σ : ℕ→ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>d.eulerContinuousLaw T (σ n+1) (planarEulerMesh T (σ n)) μ₀) atTop (𝓝 P) ∧
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      (∀v : ℝ×ℝ,v=(1,0) ∨ v=(0,1) → ∀s t : Icc (0:ℝ) T,
        (∫⁻f,ENNReal.ofReal (((v.1*(f t).1+v.2*(f t).2)-
          (v.1*(f s).1+v.2*(f s).2))^4)
          ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
          ENNReal.ofReal (48*Real.exp (K*(Real.sqrt T+1/2))*(t.1-s.1)^2)) := by
  let Pn:=fun n=>d.eulerContinuousLaw T (n+1) (planarEulerMesh T n) μ₀
  have ht : IsTightMeasureSet (range (fun n=>(Pn n : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))):=
    d.eulerContinuousLaw_isTight ε K T hε hK hT hbd hbc hell μ₀
      (fun n=>n+1) (planarEulerMesh T) (planarEulerMesh_pos T hT)
      (fun n=>(planarEulerMesh_covers T n).ge)
  have ht' : IsTightMeasureSet {ν : Measure C(Icc (0:ℝ) T,ℝ×ℝ) |
      ∃p∈range Pn,(p : Measure C(Icc (0:ℝ) T,ℝ×ℝ))=ν}:=by
    convert ht using 1
    ext ν
    simp only [mem_ofPred_eq,mem_range]
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩; exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩
  have hc:=isCompact_closure_of_isTightMeasureSet (S:=range Pn) ht'
  obtain ⟨P,_,σ,hσ,hlim⟩:=hc.tendsto_subseq (fun n=>subset_closure (mem_range_self n))
  refine ⟨P,σ,hσ,hlim,?_,?_⟩
  · have hz:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n=>Pn (σ n)) P hlim (f:=fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩) (by fun_prop)
    have he (n : ℕ) : (Pn (σ n)).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀:=
      d.eulerContinuousLaw_initial T hT.le (σ n+1) (planarEulerMesh T (σ n))
        (planarEulerMesh_pos T hT (σ n)).ne' μ₀
    simp_rw [he] at hz
    exact tendsto_nhds_unique hz tendsto_const_nhds
  · intro v hv
    apply planarContinuousPath_fourth_moment_limit P _ hlim
      (48*Real.exp (K*(Real.sqrt T+1/2))) v
    intro n s t
    exact d.eulerContinuousLaw_coordinate_fourth ε K (planarEulerMesh T (σ n)) T hε hK
      (planarEulerMesh_pos T hT (σ n)) hbd hbc hell μ₀ v hv (σ n+1)
      (planarEulerMesh_covers T (σ n)).ge s t

end PlanarCoefficientField
end
end LSV
