import LSV.Classical.WholeSpaceOriginalCoordinateLocalizers
import LSV.Classical.WholeSpaceOriginalCoefficientProcesses
import LSV.PlanarStoppedCovarianceMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d:OriginalLSVCoefficientValues} {hT:0<d.T} {lam:ℝ} {hlam:0≤lam}
    {μ₀:ProbabilityMeasure (ℝ×ℝ)} (C:d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The original nonlinear law admits continuous coordinate local
martingales with all three actual covariance compensators. One common
exhausting sequence carries both coordinate and product martingales.
No martingale, compensator, version or localizer is supplied in input. -/
theorem exists_global_path_law_original_covariance_martingales
    (H:WholeSpaceGeneratorFluxes C) (hlampos:0<lam)
    (hi₀:Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ))) :
    ∃P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      (∀t:Icc (0:ℝ) d.T,planarPathMarginal d.T hT.le P t.1=C.law t.1) ∧
      (∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        Martingale ((C.originalPathField H).pathGeneratorCompensated φ d.T hT.le)
          (planarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))) ∧
      (letI : Fact ((0:ℝ)≤d.T) := ⟨hT.le⟩
       let μ:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ):=P
       let ℱ:=relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
       ∃V:Fin 2→Icc (0:ℝ) d.T→C(Icc (0:ℝ) d.T,ℝ×ℝ)→ℝ,
         (∀i,StronglyAdapted ℱ (V i)) ∧ (∀i u,Continuous (V i · u)) ∧ (∀i u,V i ⊥ u=0) ∧
         (∀ᵐu∂μ,∀i t,V i t u=(C.originalPathField H).pathCompensated d.T hT.le i t u) ∧
         (∀i,ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ (V i) μ) ∧
         (∀i j,ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ
           (fun t u=>V i t u*V j t u-(C.originalPathField H).pathCovariance d.T hT.le
             (PlanarCoefficientField.coordinateCovarianceIndex i j) t u) μ) ∧
         ∃σ:ℕ→C(Icc (0:ℝ) d.T,ℝ×ℝ)→Icc (0:ℝ) d.T,
           (∀n,IsStoppingTime ℱ (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T)))) ∧
           (∀ᵐu∂μ,Monotone (σ · u)) ∧ (∀ᵐu∂μ,∃N:ℕ,∀n≥N,σ n u=⊤) ∧
           (∀n i t u,‖V i (min t (σ n u)) u‖≤(n+1:ℝ)) ∧
           (∀n i,Martingale (fun t u=>V i (min t (σ n u)) u) ℱ μ) ∧
           ∀n i j,Martingale (fun t u=>V i (min t (σ n u)) u*V j (min t (σ n u)) u-
             (C.originalPathField H).pathCovariance d.T hT.le
               (PlanarCoefficientField.coordinateCovarianceIndex i j) (min t (σ n u)) u) ℱ μ) := by
  letI : Fact ((0:ℝ)≤d.T) := ⟨hT.le⟩
  obtain ⟨P,hmarg,hcompact,_,V,hVa,hVc,hV0,hVl,hVe,σ,hσ,hspace,hσm,hσend,hb,hσM⟩:=
    C.exists_global_path_law_original_coordinate_localizers H hlampos hi₀
  let μ:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ):=P
  let ℱ:=relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  let c:=C.originalPathField H
  have hk : narrowContinuousKernel (planarPathMarginal d.T hT.le P)
      (planarPathMarginal_continuous d.T hT.le P)=ᵐ[compactTimeMeasure d.T]
        narrowContinuousKernel C.law C.continuous := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc:MeasurableSet (Icc (0:ℝ) d.T))]
      with t ht
    exact congrArg (fun ν:ProbabilityMeasure (ℝ×ℝ)=>(ν:Measure (ℝ×ℝ))) (hmarg ⟨t,ht⟩)
  have hocc:=Measure.compProd_congr hk
  have hi (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) :
      Integrable (c.generator φ) ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)) := by
    rw [hocc]
    exact C.originalPathField_generator_integrable H φ hφ hc
  obtain ⟨hD,hC⟩:=C.original_path_field_coefficients_integrable_timeLaw H P hmarg
  have hQM (n:ℕ) (i j:Fin 2):Martingale
      (fun t u=>V i (min t (σ n u)) u*V j (min t (σ n u)) u-
        c.pathCovariance d.T hT.le (PlanarCoefficientField.coordinateCovarianceIndex i j) (min t (σ n u)) u) ℱ μ := by
    apply d.planar_covariance_martingale_on_common_stop hT c P hi hcompact hD hC V hVc hVe
      (σ n) (hσ n) (n+1) _ (hσM n) (n+1:ℝ) (hb n) i j
    simpa only [Nat.cast_add,Nat.cast_one] using hspace n
  refine ⟨P,hmarg,hcompact,V,hVa,hVc,hV0,hVe,hVl,?_,σ,hσ,hσm,hσend,hb,hσM,hQM⟩
  intro i j
  have hz:∀u,V i ⊥ u*V j ⊥ u-c.pathCovariance d.T hT.le
      (PlanarCoefficientField.coordinateCovarianceIndex i j) ⊥ u=0 := by
    intro u
    rw [hV0 i u,hV0 j u]
    change 0*0-c.pathCovariance d.T hT.le (PlanarCoefficientField.coordinateCovarianceIndex i j) ⟨0,le_rfl,hT.le⟩ u=0
    rw [c.pathCovariance_zero,mul_zero,sub_zero]
  apply d.locally_martingale_of_compact_stops hT.le μ ℱ _ (ae_of_all _ hz) σ hσ hσm _ (fun n=>hQM n i j)
  filter_upwards [hσend] with u hu
  obtain ⟨N,hN⟩:=hu
  exact ⟨N,fun n hn=>congrArg Subtype.val (hN n hn)⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
