import LSV.PlanarEulerExteriorInflow
import LSV.Classical.WholeSpaceGaussianPathLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- For the actual localized Gaussian Euler family, the sum of transitions
entering a smaller ball from outside a fixed buffer vanishes. Its reference
laws are the actual unlocalized Gaussian-smoothed Fokker--Planck curve.
No moment of its initial price coordinate is used. This is the far-field
part of adjoint consistency, not the still-needed near-field defect bound. -/
theorem localizedGaussianEuler_exterior_inflow_tendsto
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m : ℕ) (R gap : ℝ) (hgap : 0<gap) :
    Tendsto (fun n=>∑ k ∈ Finset.range (n+1),
      (((C.localizedGaussianField H ε m).eulerStep
        ((k:ℝ)*planarEulerMesh d.T n) (planarEulerMesh d.T n)).kernel ∘ₘ
        (C.timeGaussianLaw ε ((k:ℝ)*planarEulerMesh d.T n) : Measure (ℝ×ℝ)).restrict
          {z | R+gap≤‖z‖}) (Metric.ball 0 R)) atTop (𝓝 0) := by
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε m
  apply PlanarCoefficientField.eulerStep_exterior_inflow_sum_tendsto
    (fun _=>C.localizedGaussianField H ε m) ε K d.T hε hK
    (planarEulerMesh d.T) (planarEulerMesh_pos d.T hT)
    (fun n=>?_) (planarEulerMesh_tendsto_zero d.T)
    (fun n=>n+1) (fun n=>(planarEulerMesh_covers d.T n).le)
    (fun n k=>(k:ℝ)*planarEulerMesh d.T n)
    (fun n k hk=>?_) (fun n k hk=>?_) (fun n k hk=>?_)
    (fun n k=>C.timeGaussianLaw ε ((k:ℝ)*planarEulerMesh d.T n)) R gap hgap
  · dsimp [planarEulerMesh]
    exact div_le_self hT.le (by norm_cast; omega)
  · exact ae_restrict_of_ae (hb.mono (fun t ht i z=>(ht.1 i).1 z))
  · exact ae_restrict_of_ae (hb.mono (fun t ht i z=>(ht.2 i).1 z))
  · exact ae_restrict_of_ae (C.localizedGaussianCovariance_elliptic H ε hε m)

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
