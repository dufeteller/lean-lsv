import LSV.Classical.WholeSpaceGaussianGeneratorApproximation
import LSV.Classical.WholeSpaceGaussianStoppedTestLimitData
import LSV.PlanarBorelObservationLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d:OriginalLSVCoefficientValues} {hT:0<d.T} {lam:ℝ} {hlam:0≤lam}
    {μ₀:ProbabilityMeasure (ℝ×ℝ)} (C:d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The same extracted global path law satisfies every compact smooth
original-generator martingale identity. Neither the identities nor a
generator approximation budget is supplied as an input. -/
theorem exists_global_path_law_original_generator_martingales
    (H:WholeSpaceGeneratorFluxes C) (hlampos:0<lam)
    (hi₀:Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ))) :
    ∃P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      (∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le P t.1=C.law t.1) ∧
      ∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        Martingale ((C.originalPathField H).pathGeneratorCompensated φ d.T hT.le)
          (planarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) := by
  obtain ⟨n,Pn,σ,P,hσ,hlim,hmarg,hd,hb,hzero⟩ :=
    C.exists_global_path_limit_with_stopped_tests H hlampos hi₀
  let ε := fun m=>planarEulerMesh 1 (σ m)
  let R := fun m=>2*((n (σ m):ℝ)+1)
  have hε (m:ℕ) : 0<ε m := planarEulerMesh_pos 1 (by norm_num) (σ m)
  have he : Tendsto ε atTop (𝓝 0) := (planarEulerMesh_tendsto_zero 1).comp hσ.tendsto_atTop
  have hexit : Tendsto (fun m=>(Pn (σ m):Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)).real
      {u | ¬PlanarPathAlive (R m) ⟨d.T,hT.le,le_rfl⟩ u}) atTop (𝓝 0) :=
    squeeze_zero (fun _=>measureReal_nonneg) (fun m=>hb (σ m)) he
  have hk : narrowContinuousKernel (planarPathMarginal d.T hT.le P)
      (planarPathMarginal_continuous d.T hT.le P)=ᵐ[compactTimeMeasure d.T]
        narrowContinuousKernel C.law C.continuous := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc:MeasurableSet (Icc (0:ℝ) d.T))]
      with t ht
    exact congrArg (fun ν:ProbabilityMeasure (ℝ×ℝ)=>(ν:Measure (ℝ×ℝ))) (hmarg ⟨t,ht⟩)
  have hocc := Measure.compProd_congr hk
  refine ⟨P,hmarg,?_⟩
  intro φ hφ hc
  apply C.original_generator_martingale_of_past_tests H P hmarg φ hφ hc
  intro s t hst B hpast
  obtain ⟨A,hA⟩ := hφ.continuous.bounded_above_of_compact_support hc
  let Φ:(ℝ×ℝ)→ᵇℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.continuous A hA
  let f := (C.originalPathField H).generator φ
  let fn := fun m=>(C.localizedGaussianField H (ε m) (4*n (σ m)+3)).generator φ
  have hfi : Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
      (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)) := by
    rw [hocc]
    exact C.originalPathField_generator_integrable H φ hφ hc
  have hfni (m:ℕ) : Integrable (fn m)
      (planarKilledOccupation d.T hT.le (Pn (σ m)) (R m) ⟨d.T,hT.le,le_rfl⟩) :=
    C.localizedGaussian_generator_integrable_killed H (ε m) (hε m) (n (σ m)) (Pn (σ m))
      (hd (σ m)) _ φ hφ hc
  have hz (m:ℕ) : (∫u,planarStoppedTestObservation d.T hT.le (R m) Φ (fn m) B s t u
      ∂(Pn (σ m):Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))=0 := hzero (σ m) φ hφ hc s t hst B hpast
  have happ : ∀δ:ℝ,0<δ→∃g:(ℝ×(ℝ×ℝ))→ᵇℝ,
      (∫w,|f w-g w| ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))≤δ ∧
      ∀ᶠm in atTop,(∫w,|fn m w-g w|
        ∂planarKilledOccupation d.T hT.le (Pn (σ m)) (R m) ⟨d.T,hT.le,le_rfl⟩)≤δ := by
    intro δ hδ
    obtain ⟨g,hg,ha⟩ := C.original_generator_exists_continuous_diagonal_approximation H φ hφ hc δ hδ
    refine ⟨g,?_,ha ε hε he (Pn ∘ σ) (n ∘ σ) (fun m=>hd (σ m))⟩
    rw [hocc]
    exact hg
  have hzlim := planar_borel_observation_limit d.T hT.le Φ P (Pn ∘ σ) hlim R hexit f
    ((C.originalPathField H).generator_measurable φ hφ) hfi fn
    (fun m=>(C.localizedGaussianField H (ε m) (4*n (σ m)+3)).generator_measurable φ hφ)
    hfni s t B hz happ
  refine (integral_congr_ae (ae_of_all _ (fun u=>?_))).trans hzlim
  dsimp [PlanarCoefficientField.pathGeneratorCompensated,Φ,f]
  ring

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
