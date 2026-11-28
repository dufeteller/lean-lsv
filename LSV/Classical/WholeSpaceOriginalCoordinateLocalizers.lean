import LSV.Classical.WholeSpaceOriginalGeneratorMartingales
import LSV.ContinuousMartingalePairBoundedStops
import LSV.LocalMartingaleContinuousVersion
import LSV.PlanarPolynomialGenerator
import LSV.PlanarCenteredProductMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d:OriginalLSVCoefficientValues} {hT:0<d.T} {lam:ℝ} {hlam:0≤lam}
    {μ₀:ProbabilityMeasure (ℝ×ℝ)} (C:d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- On the same global LSV law, construct regular versions of both original
compensated coordinates and one exhausting sequence making both bounded true
martingales. Neither coordinate martingales nor their quadratic compensators
are inputs. The compact-test identities are retained for the next product step. -/
theorem exists_global_path_law_original_coordinate_localizers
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
       (∀n:ℕ,∀i j:Fin 2,Martingale (fun t u=>
          (C.originalPathField H).pathCenteredProductGeneratorCompensated d.T hT.le i j
            (min t (planarPathExit d.T hT.le (n:ℝ) u)) u) ℱ μ) ∧
       ∃V:Fin 2→Icc (0:ℝ) d.T→C(Icc (0:ℝ) d.T,ℝ×ℝ)→ℝ,
         (∀i,StronglyAdapted ℱ (V i)) ∧ (∀i u,Continuous (V i · u)) ∧
         (∀i u,V i ⊥ u=0) ∧
         (∀i,ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ (V i) μ) ∧
         (∀ᵐu∂μ,∀i t,V i t u=(C.originalPathField H).pathCompensated d.T hT.le i t u) ∧
         ∃σ:ℕ→C(Icc (0:ℝ) d.T,ℝ×ℝ)→Icc (0:ℝ) d.T,
           (∀n,IsStoppingTime ℱ (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T)))) ∧
           (∀n u,σ n u≤planarPathExit d.T hT.le (n+1:ℝ) u) ∧
           (∀ᵐu∂μ,Monotone (σ · u)) ∧ (∀ᵐu∂μ,∃N:ℕ,∀n≥N,σ n u=⊤) ∧
           (∀n i t u,‖V i (min t (σ n u)) u‖≤(n+1:ℝ)) ∧
           ∀n i,Martingale (fun t u=>V i (min t (σ n u)) u) ℱ μ) := by
  obtain ⟨P,hmarg,hcompact⟩:=C.exists_global_path_law_original_generator_martingales H hlampos hi₀
  refine ⟨P,hmarg,hcompact,?_⟩
  letI : Fact ((0:ℝ)≤d.T) := ⟨hT.le⟩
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
  refine ⟨(fun n i j=>d.planar_centered_product_stopped_martingale_of_compact_tests
    hT c P hi hcompact n i j),?_⟩
  have hr (i:Fin 2) : ∃V:Icc (0:ℝ) d.T→C(Icc (0:ℝ) d.T,ℝ×ℝ)→ℝ,
      StronglyAdapted ℱ V ∧ (∀u,Continuous (V · u)) ∧ (∀u,V ⊥ u=0) ∧
      (∀ᵐu∂μ,∀t,V t u=c.pathCompensated d.T hT.le i t u) ∧
      ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ V μ := by
    let M:=c.pathCompensated d.T hT.le i
    have hMa:StronglyAdapted ℱ M := by
      intro t
      apply StronglyMeasurable.mono _ (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)
      apply planarPathPast_stronglyMeasurable_of_measurable t (M t)
      · change Measurable (c.pathCompensated d.T hT.le i t)
        rw [←c.pathGeneratorCompensated_coordinate]
        exact c.pathGeneratorCompensated_measurable (planarPathCoordinate i) (planarPathCoordinate_smooth i) d.T hT.le t
      · exact c.pathCompensated_past d.T hT.le i t
    have hMl:ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ M μ := by
      have hh:=d.planar_smooth_generator_local_martingale_of_compact_tests hT c P hi hcompact
        (planarPathCoordinate i) (planarPathCoordinate_smooth i)
      rwa [c.pathGeneratorCompensated_coordinate] at hh
    have hdri:Integrable (c.drift i) ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)) := by
      rw [hocc]
      fin_cases i
      · exact (C.generatorCoefficientVector_integrable_occupation H 0).neg.div_const 2
      · exact C.generatorCoefficientVector_integrable_occupation H 3
    have hgen : c.generator (planarPathCoordinate i)=c.drift i := funext (c.generator_coordinate i)
    have hGi:Integrable (c.generator (planarPathCoordinate i))
        ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel (planarPathMarginal d.T hT.le P)
          (planarPathMarginal_continuous d.T hT.le P)) := hgen.symm ▸ hdri
    have hMc:=c.pathGeneratorCompensated_continuous_time_of_occupation (planarPathCoordinate i)
      (planarPathCoordinate_smooth i) d.T hT.le P hGi
    rw [c.pathGeneratorCompensated_coordinate] at hMc
    have hM0:∀u,M ⊥ u=0 := c.pathCompensated_zero d.T hT.le i
    obtain ⟨V,hVa,hVc,hV0,hVe,hVl⟩:=d.local_martingale_exists_regular_continuous_version hT μ ℱ M hMa hMl hMc hM0
    simp only [ℱ,relativeCompletedFiltration_idempotent] at hVa hVl
    exact ⟨V,hVa,hVc,hV0,hVe,hVl⟩
  choose V hVa hVc hV0 hVe hVl using hr
  obtain ⟨σ,hσ,hσm,hσend,hb,hσM⟩:=d.continuous_local_martingale_pair_common_bounded_stops
    hT μ ℱ V hVl hVa hVc hV0
  let χ:=fun n:ℕ=>planarPathExit d.T hT.le (n+1:ℝ)
  have hχ (n:ℕ):IsStoppingTime ℱ (fun u=>(χ n u:WithTop (Icc (0:ℝ) d.T))) :=
    fun t=>le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t _
      (planarPathExit_isStoppingTime d.T hT.le (n+1:ℝ) t)
  let ζ:=fun (n:ℕ) u=>min (σ n u) (χ n u)
  have hζ (n:ℕ):IsStoppingTime ℱ (fun u=>(ζ n u:WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [ζ,WithTop.coe_min] using (hσ n).min (hχ n)
  refine ⟨V,hVa,hVc,hV0,hVl,ae_all_iff.mpr hVe,ζ,hζ,(fun n u=>min_le_right _ _),?_,?_,?_,?_⟩
  · filter_upwards [hσm] with u hu
    intro m n hmn
    apply min_le_min (hu hmn)
    exact energyLevelStop_mono_level (fun t (v:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>‖planarStoppedPath t v‖) u
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
  · filter_upwards [hσend] with u hu
    obtain ⟨N,hN⟩:=hu
    obtain ⟨K,hK⟩:=energyLevelStop_exhausts
      (fun t (v:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>‖planarStoppedPath t v‖) planarStoppedPath_norm_monotone u
    exact ⟨max N K,fun n hn=>by
      dsimp only [ζ,χ,planarPathExit]
      rw [hN n ((le_max_left N K).trans hn),hK n ((le_max_right N K).trans hn),min_self]⟩
  · intro n i t u
    have hh:=hb n i (min t (ζ n u)) u
    rw [min_eq_left ((min_le_right _ _).trans (min_le_left (σ n u) (χ n u)))] at hh
    exact hh
  · intro n i
    have hh:=d.continuous_martingale_stopped hT μ ℱ _ (hσM n i)
      (fun u=>(hVc i u).comp (continuous_id.min continuous_const)) (χ n) (hχ n)
    convert hh using 1
    funext t u
    congr 1
    dsimp only [ζ]
    ac_rfl

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
