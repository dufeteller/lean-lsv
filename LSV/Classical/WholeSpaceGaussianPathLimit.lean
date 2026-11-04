import LSV.Classical.WholeSpaceGaussianEuler
import LSV.PlanarContinuousPathLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Continuous interpolants of the actual localized Euler scheme, with
the initial law of the same Gaussian-regularized density curve. -/
def localizedGaussianEulerContinuousLaw (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (m n : ℕ) : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ) :=
  (C.localizedGaussianField H ε m).eulerContinuousLaw d.T (n+1)
    (planarEulerMesh d.T n) (C.timeGaussianLaw ε 0)

theorem localizedGaussianEulerContinuousLaw_initial (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (m n : ℕ) :
    (C.localizedGaussianEulerContinuousLaw H ε m n).map
      (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε := by
  rw [localizedGaussianEulerContinuousLaw,
    PlanarCoefficientField.eulerContinuousLaw_initial _ _ hT.le _ _
      (planarEulerMesh_pos d.T hT n).ne',C.timeGaussianLaw_initial]

/-- A genuine continuous-path probability is constructed from C and its
original G0 moment budget. No tightness, path law, increment estimate or
moment of the initial price is supplied as an additional premise. This
theorem does not yet identify the martingale problem of the path limit. -/
theorem localizedGaussianEuler_exists_continuous_path_limit
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃K : ℝ,0≤K ∧ ∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),∃σ : ℕ→ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>C.localizedGaussianEulerContinuousLaw H ε m (σ n))
        atTop (𝓝 P) ∧
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
      (∀v : ℝ×ℝ,v=(1,0) ∨ v=(0,1) → ∀s t : Icc (0:ℝ) d.T,
        (∫⁻f,ENNReal.ofReal (((v.1*(f t).1+v.2*(f t).2)-
          (v.1*(f s).1+v.2*(f s).2))^4)
          ∂(P : Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))≤
          ENNReal.ofReal (48*Real.exp (K*(Real.sqrt d.T+1/2))*(t.1-s.1)^2)) := by
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε m
  obtain ⟨P,σ,hσ,hlim,hinit,hm⟩:=
    (C.localizedGaussianField H ε m).euler_exists_continuous_path_limit ε K d.T hε hK hT
      (hb.mono (fun t ht i=>(ht.1 i).1))
      (hb.mono (fun t ht i=>(ht.2 i).1))
      (C.localizedGaussianCovariance_elliptic H ε hε m) (C.timeGaussianLaw ε 0)
  rw [C.timeGaussianLaw_initial] at hinit
  exact ⟨K,hK,P,σ,hσ,hlim,hinit,hm⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
