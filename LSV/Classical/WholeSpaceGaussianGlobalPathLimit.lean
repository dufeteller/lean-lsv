import LSV.Classical.WholeSpaceGaussianStoppedPathTightness
import LSV.Classical.WholeSpaceGaussianDiagonalMarginals
import LSV.TightnessVanishingExit
import LSV.PlanarContinuousPathLimit
import LSV.PlanarPathOccupationL1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Extract a genuine global law on continuous planar paths from the
constructed localized SDEs. Its initial law, every marginal and its
occupation density are those of the same original Fokker--Planck curve.
This statement does not yet assert the original martingale problem. -/
theorem localizedGaussianEuler_diagonal_path_limit
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℕ→ℝ) (hε : ∀m,0<ε m) (hε₁ : ∀m,ε m≤1) (he : Tendsto ε atTop (𝓝 0)) :
    ∃n : ℕ→ℕ,∃P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      ∃σ : ℕ→ℕ,∃Pideal : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      (∀m,m≤n m) ∧
      (∀m,(P m).map (fun u=>u ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ (ε m)) ∧
      (∀m,d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H (ε m) (4*n m+3)) (P m)) ∧
      (∀m,∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T (P m) (2*((n m:ℝ)+1)) s≤
        (C.timeGaussianLaw (ε m) s.1:Measure (ℝ×ℝ))) ∧
      (∀m,(P m:Measure _).real
        {u | ¬PlanarPathAlive (2*((n m:ℝ)+1)) ⟨d.T,hT.le,le_rfl⟩ u}≤ε m) ∧
      StrictMono σ ∧ Tendsto (P ∘ σ) atTop (𝓝 Pideal) ∧
      (∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le Pideal t.1=C.law t.1) ∧
      Pideal.map (fun u=>u ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      (compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le Pideal)
        (planarPathMarginal_continuous d.T hT.le Pideal)=
          ((compactTimeMeasure d.T).prod volume).withDensity (fun w=>ENNReal.ofReal (C.density w)) ∧
      (∀m,∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        Martingale ((C.localizedGaussianField H (ε m) (4*n m+3)).pathGeneratorCompensated φ d.T hT.le)
          (planarNaturalPathFiltration d.T) (P m:Measure _)) := by
  obtain ⟨n,P,hn,hinit,hS,hd,hb,hm,hM⟩ :=
    C.localizedGaussianEuler_diagonal_marginals_with_test_martingales H hlampos hi₀ ε hε he
  have hstop := C.localizedGaussian_exit_stopped_paths_isTight H hlampos hi₀ ε hε hε₁ n P hinit hS hd
  have ht := tight_of_exit_stopped_tight_and_vanishing_exit d.T hT.le P
    (fun m=>2*((n m:ℝ)+1)) ε he hstop hb
  have ht' : IsTightMeasureSet {ν : Measure C(Icc (0:ℝ) d.T,ℝ×ℝ) |
      ∃p∈range P,(p:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))=ν} := by
    convert ht using 1
    ext ν
    constructor
    · rintro ⟨p,⟨m,rfl⟩,rfl⟩; exact ⟨m,rfl⟩
    · rintro ⟨m,rfl⟩; exact ⟨_,⟨m,rfl⟩,rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet (S:=range P) ht'
  obtain ⟨Pideal,_,σ,hσ,hlim⟩ := hc.tendsto_subseq (fun m=>subset_closure (mem_range_self m))
  have hmarg := planarPath_limit_marginals_of_diagonal d.T hT.le P C.law hm σ hσ Pideal hlim
  refine ⟨n,P,σ,Pideal,hn,hinit,hS,hd,hb,hσ,hlim,hmarg,?_,?_,hM⟩
  · have hh := hmarg ⟨0,⟨le_rfl,hT.le⟩⟩
    rw [planarPathMarginal_of_mem,C.initial] at hh
    exact hh
  · have hk : narrowContinuousKernel (planarPathMarginal d.T hT.le Pideal)
        (planarPathMarginal_continuous d.T hT.le Pideal)=ᵐ[compactTimeMeasure d.T]
          narrowContinuousKernel C.law C.continuous := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T))]
        with t ht
      exact congrArg (fun ν:ProbabilityMeasure (ℝ×ℝ)=>(ν:Measure (ℝ×ℝ))) (hmarg ⟨t,ht⟩)
    rw [Measure.compProd_congr hk]
    exact C.occupation

/-- A global continuous-path realization of the already constructed
Fokker--Planck curve, with no smoothing sequence supplied as a premise. -/
theorem exists_global_path_law
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ))) :
    ∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      (∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le P t.1=C.law t.1) ∧
      P.map (fun u=>u ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      (compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le P)
        (planarPathMarginal_continuous d.T hT.le P)=
          ((compactTimeMeasure d.T).prod volume).withDensity (fun w=>ENNReal.ofReal (C.density w)) := by
  have hε₁ (m:ℕ) : planarEulerMesh 1 m≤1 := by
    unfold planarEulerMesh
    rw [div_le_iff₀ (by positivity)]
    simp only [one_mul]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  obtain ⟨_,_,_,P,_,_,_,_,_,_,_,hm,hi,ho,_⟩ := C.localizedGaussianEuler_diagonal_path_limit
    H hlampos hi₀ (planarEulerMesh 1) (planarEulerMesh_pos 1 (by norm_num)) hε₁
      (planarEulerMesh_tendsto_zero 1)
  exact ⟨P,hm,hi,ho⟩

/-- The original Borel coefficient integrals exist along the same global
paths and have continuous time primitives. Integrability is derived from
the identified occupation and original flux budgets, not imposed on P. -/
theorem global_path_generator_coefficients_integrable
    (H : WholeSpaceGeneratorFluxes C)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hmarg : ∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le P t.1=C.law t.1)
    (i : Fin 4) :
    (∀ᵐu∂(P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)),
      Integrable (fun s=>C.generatorCoefficientVector i (s,u (scalarTimeClamp d.T hT.le s)))
        (compactTimeMeasure d.T)) ∧
    (∀ᵐu∂(P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)),
      Continuous (fun t:Icc (0:ℝ) d.T=>
        planarPathCoefficientIntegral (C.generatorCoefficientVector i) d.T hT.le t u)) := by
  have hk : narrowContinuousKernel (planarPathMarginal d.T hT.le P)
      (planarPathMarginal_continuous d.T hT.le P)=ᵐ[compactTimeMeasure d.T]
        narrowContinuousKernel C.law C.continuous := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T))]
      with t ht
    exact congrArg (fun ν:ProbabilityMeasure (ℝ×ℝ)=>(ν:Measure (ℝ×ℝ))) (hmarg ⟨t,ht⟩)
  have hi : Integrable (C.generatorCoefficientVector i)
      ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le P)
        (planarPathMarginal_continuous d.T hT.le P)) := by
    rw [Measure.compProd_congr hk]
    exact C.generatorCoefficientVector_integrable_occupation H i
  exact ⟨(planarPathOccupation_integrable_pairing d.T hT.le P _
    (C.generatorCoefficientVector_measurable H i) hi).1,
    planarPathOccupation_continuous_primitive d.T hT.le P _
      (C.generatorCoefficientVector_measurable H i) hi⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
