import LSV.PlanarOriginalStoppedPiece
import LSV.Classical.WholeSpaceGaussianKilledCoefficientEquality

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Construct the truncated coordinate integral for the actual localized
SDE and bound its distance to the original stopped integral. No integral
certificate, residual identity or residual convergence is an input. -/
theorem localizedGaussian_constructed_residual
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hS : d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) P)
    (hd : ∀s:Icc (0:ℝ) d.T, planarKilledLaw d.T P (2*((n:ℝ)+1)) s ≤
      (C.timeGaussianLaw ε s.1 : Measure (ℝ×ℝ)))
    (i : Fin 2) (K : ℝ) (hK : 0≤K) :
    let F := C.localizedGaussianField H ε (4*n+3)
    let k : Fin 3 := if i=0 then 0 else 2
    let j : Fin 4 := if i=0 then 0 else 2
    let τ := planarPathExit d.T hT.le (2*((n:ℝ)+1))
    let ℱ := relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)
    ∃ W I B : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ),
      FiniteHorizonBrownian d.T hT.le (P:Measure _) ℱ (fun t u=>W u t) ∧
      (∀ᵐu∂(P:Measure _), ∀t : Icc (0:ℝ) d.T,
        planarPathCoordinate i (u t)=planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩)+
          planarPathCoefficientIntegral (F.drift i) d.T hT.le t u+I u t) ∧
      d.LocalizedBracketIntegralPiece hT.le (P:Measure _) ℱ (fun t u=>W u t)
        (fun s u=>Real.sqrt (clip K (F.covariance k (s,u (scalarTimeClamp d.T hT.le s))-ε)+ε))
        (fun _ _=>1) τ B ∧
      Integrable (fun u=>‖scalarStoppedPath (τ u) (I u)-B u‖^2) (P:Measure _) ∧
      (∫u, ‖scalarStoppedPath (τ u) (I u)-B u‖^2 ∂(P:Measure _)) ≤
        4*(∫w, |C.generatorCoefficientVector j w-clip K (C.generatorCoefficientVector j w)|
          ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous)) := by
  let F := C.localizedGaussianField H ε (4*n+3)
  let k : Fin 3 := if i=0 then 0 else 2
  obtain ⟨W₀,W₁,I₀,I₁,hW₀,hW₁,_,hI₀,hI₁,he⟩ := hS
  have hex : ∃ W I : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ),
      FiniteHorizonBrownian d.T hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) (fun t u=>W u t) ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) (fun t u=>W u t)
        (fun s u=>Real.sqrt (F.covariance k (s,u (scalarTimeClamp d.T hT.le s)))) I ∧
      (∀ᵐu∂(P:Measure _), ∀t : Icc (0:ℝ) d.T,
        planarPathCoordinate i (u t)=planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩)+
          planarPathCoefficientIntegral (F.drift i) d.T hT.le t u+I u t) := by
    fin_cases i
    · refine ⟨W₀,I₀,hW₀,hI₀,?_⟩
      exact he.mono (fun u hu t => congrArg Prod.fst (hu t))
    · refine ⟨W₁,I₁,hW₁,hI₁,?_⟩
      exact he.mono (fun u hu t => congrArg Prod.snd (hu t))
  obtain ⟨W,I,hW,hI,heI⟩ := hex
  obtain ⟨M,hM,L,hbounds⟩ := C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε (4*n+3)
  have hb : ∀ᵐs∂volume, ∀z, |F.covariance k (s,z)|≤M :=
    hbounds.mono (fun s hs z => by simpa only [Real.norm_eq_abs] using (hs.2 k).1 z)
  obtain ⟨hocc,hbudget⟩ := C.localizedGaussian_diffusion_residual_occupation H ε hε n P hd
    ⟨d.T,hT.le,le_rfl⟩ i K hK
  obtain ⟨B,hB,hi,hmax⟩ := d.planar_local_diffusion_residual_bound hT P W I hW
    (F.covariance k) (F.covariance_measurable k) M hM hb hI
    (2*((n:ℝ)+1)) K ε hK hocc
  exact ⟨W,I,B,hW,heI,hB,hi,hmax.trans (mul_le_mul_of_nonneg_left hbudget (by norm_num))⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
