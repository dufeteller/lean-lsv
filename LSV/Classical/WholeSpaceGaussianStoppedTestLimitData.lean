import LSV.Classical.WholeSpaceGaussianGlobalPathLimit
import LSV.PlanarStoppedPastTests

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d:OriginalLSVCoefficientValues} {hT:0<d.T} {lam:ℝ} {hlam:0≤lam}
    {μ₀:ProbabilityMeasure (ℝ×ℝ)} (C:d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Actual converging path laws with their weighted stopped-test
identities. These identities are constructed from the same Euler limits
as the domination, vanishing exits and marginal identifications. -/
theorem exists_global_path_limit_with_stopped_tests
    (H:WholeSpaceGeneratorFluxes C) (hlampos:0<lam)
    (hi₀:Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ))) :
    ∃n:ℕ→ℕ,∃P:ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      ∃σ:ℕ→ℕ,∃Pideal:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      StrictMono σ ∧ Tendsto (P ∘ σ) atTop (𝓝 Pideal) ∧
      (∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le Pideal t.1=C.law t.1) ∧
      (∀m,∀t:Icc (0:ℝ) d.T,planarKilledLaw d.T (P m) (2*((n m:ℝ)+1)) t≤
        (C.timeGaussianLaw (planarEulerMesh 1 m) t.1:Measure (ℝ×ℝ))) ∧
      (∀m,(P m:Measure _).real
        {u | ¬PlanarPathAlive (2*((n m:ℝ)+1)) ⟨d.T,hT.le,le_rfl⟩ u}≤planarEulerMesh 1 m) ∧
      (∀m,∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        ∀s t:Icc (0:ℝ) d.T,s≤t→∀B:C(Icc (0:ℝ) d.T,ℝ×ℝ)→ᵇℝ,PlanarPathPast s B→
          let c := C.localizedGaussianField H (planarEulerMesh 1 m) (4*n m+3)
          let τ := planarPathExit d.T hT.le (2*((n m:ℝ)+1))
          (∫u,B u*(φ (u (min t (τ u)))-φ (u (min s (τ u)))-
            planarPathCoefficientIntegral (c.generator φ) d.T hT.le (min t (τ u)) u+
            planarPathCoefficientIntegral (c.generator φ) d.T hT.le (min s (τ u)) u)
              ∂(P m:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))=0) := by
  have hε (m:ℕ) : 0<planarEulerMesh 1 m := planarEulerMesh_pos 1 (by norm_num) m
  have hε₁ (m:ℕ) : planarEulerMesh 1 m≤1 := by
    unfold planarEulerMesh
    rw [div_le_iff₀ (by positivity)]
    simp only [one_mul]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  obtain ⟨n,P,σ,Pideal,_,_,_,hd,hb,hσ,hlim,hm,_,_,hM⟩ :=
    C.localizedGaussianEuler_diagonal_path_limit H hlampos hi₀ (planarEulerMesh 1) hε hε₁
      (planarEulerMesh_tendsto_zero 1)
  refine ⟨n,P,σ,Pideal,hσ,hlim,hm,hd,hb,?_⟩
  intro m φ hφ hcφ s t hst B hpast
  obtain ⟨K,hK,L,hbud⟩ := C.localizedGaussianField_uniform_global_budget H hlampos hi₀
    (planarEulerMesh 1 m) (hε m) (4*n m+3)
  obtain ⟨A,hA,J,hgen⟩ := (C.localizedGaussianField H (planarEulerMesh 1 m) (4*n m+3)).generator_compact_test_bounds_lipschitz
    K hK L (hbud.mono (fun a ha i=>(ha.1 i).1)) (hbud.mono (fun a ha i=>(ha.1 i).2))
      (hbud.mono (fun a ha i=>(ha.2 i).1)) (hbud.mono (fun a ha i=>(ha.2 i).2)) φ hφ hcφ
  exact d.planar_generator_stopped_past_test_zero hT _ φ hφ A hA
    (hgen.mono (fun a ha=>ha.1)) (P m) (hM m φ hφ hcφ) (2*((n m:ℝ)+1)) s t hst B hpast

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
