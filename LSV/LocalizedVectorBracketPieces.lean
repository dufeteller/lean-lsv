import LSV.LocalizedBracketPieceRestriction
import LSV.LocalizedFiniteCrossCompensator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Original scalar local-driver data. This bundles exactly the assumptions
of the established local integral construction, not any approximating
integrals or any integral compensator. -/
structure LocalBracketInput (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)) where
  driver : Icc (0:ℝ) d.T→Ω→ℝ
  compensator : Icc (0:ℝ) d.T→Ω→ℝ
  integrand : Icc (0:ℝ) d.T→Ω→ℝ
  density : Icc (0:ℝ) d.T→Ω→ℝ
  driver_continuous : ∀ω,Continuous (driver · ω)
  driver_zero : ∀ω,driver ⟨0,le_rfl,hT.le⟩ ω=0
  compensator_adapted : StronglyAdapted ℱ compensator
  compensator_continuous : ∀ω,Continuous (compensator · ω)
  compensator_monotone : ∀ω,Monotone (compensator · ω)
  compensator_zero : ∀ω,compensator ⟨0,le_rfl,hT.le⟩ ω=0
  driver_local : ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ driver μ
  square_local : ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ
    (fun t ω=>(driver t ω)^2-compensator t ω) μ
  integrand_progressive : IsStronglyProgressive ℱ integrand
  density_progressive : IsStronglyProgressive ℱ density
  density_nonnegative : ∀t ω,0≤density t ω
  path_energy : ∀ᵐω∂μ,
    IntegrableOn (fun s=>d.progressiveRealExtension hT.le density s ω) (Ioc 0 d.T) ∧
    IntegrableOn (fun s=>(d.progressiveRealExtension hT.le integrand s ω)^2*
      d.progressiveRealExtension hT.le density s ω) (Ioc 0 d.T)
  compensator_actual : ∀ᵐω∂μ,∀t,compensator t ω=
    d.bracketDensityPrimitive (d.progressiveRealExtension hT.le density) t ω

/-- The scalar localizers are constructed from the original local driver. -/
theorem LocalBracketInput.exists_pieces
    {d:OriginalLSVCoefficientValues} {hT:0<d.T} [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω)}
    (L:d.LocalBracketInput hT μ ℱ) :
    ∃σ:ℕ→Ω→Icc (0:ℝ) d.T,
      (∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
        (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ᵐω∂μ,Monotone (σ · ω)) ∧
      (∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T) ∧
      ∀n,∃B:Ω→C(Icc (0:ℝ) d.T,ℝ),
        d.LocalizedBracketIntegralPiece hT.le μ (relativeCompletedFiltration μ ℱ) L.driver
          (d.progressiveRealExtension hT.le L.integrand) (d.progressiveRealExtension hT.le L.density) (σ n) B :=
  d.local_driver_exists_prepared_integral_pieces hT μ ℱ L.driver L.compensator
    L.driver_continuous L.driver_zero L.compensator_adapted L.compensator_continuous
    L.compensator_monotone L.compensator_zero L.driver_local L.square_local
    L.integrand L.density L.integrand_progressive L.density_progressive L.density_nonnegative
    L.path_energy L.compensator_actual

/-- Simultaneous finite integral pieces on genuinely constructed common
stopping times, with the actual mixed compensator. Only the original
cross compensator of the drivers is assumed; the integral compensator is
proved by approximation. -/
theorem local_vector_exists_common_integral_pieces
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (L R:d.LocalBracketInput hT μ ℱ)
    (C c:Icc (0:ℝ) d.T→Ω→ℝ)
    (hCc:∀ω,Continuous (C · ω)) (hC0:∀ω,C ⟨0,le_rfl,hT.le⟩ ω=0)
    (hc:IsStronglyProgressive ℱ c)
    (hCe:∀ᵐω∂μ,∀t,C t ω=d.bracketDensityPrimitive (d.progressiveRealExtension hT.le c) t ω)
    (hC:ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ
      (fun t ω=>L.driver t ω*R.driver t ω-C t ω) μ)
    (hPSD:∀t ω,(c t ω)^2≤L.density t ω*R.density t ω) :
    ∃σ:ℕ→Ω→Icc (0:ℝ) d.T,
      (∀n,IsStoppingTime (relativeCompletedFiltration μ ℱ)
        (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ᵐω∂μ,Monotone (σ · ω)) ∧
      (∀ᵐω∂μ,∃N:ℕ,∀n≥N,(σ n ω).1=d.T) ∧
      ∀n,∃J K:Ω→C(Icc (0:ℝ) d.T,ℝ),
        d.LocalizedBracketIntegralPiece hT.le μ (relativeCompletedFiltration μ ℱ) L.driver
          (d.progressiveRealExtension hT.le L.integrand) (d.progressiveRealExtension hT.le L.density) (σ n) J ∧
        d.LocalizedBracketIntegralPiece hT.le μ (relativeCompletedFiltration μ ℱ) R.driver
          (d.progressiveRealExtension hT.le R.integrand) (d.progressiveRealExtension hT.le R.density) (σ n) K ∧
        Martingale (fun t ω=>J ω t*K ω t-
          (∫s in Ioc 0 t.1,d.progressiveRealExtension hT.le L.integrand s ω*
            d.progressiveRealExtension hT.le R.integrand s ω*
            d.stoppedBracketDensity (d.progressiveRealExtension hT.le c) (σ n) s ω))
          (relativeCompletedFiltration μ ℱ) μ := by
  let 𝒢:=relativeCompletedFiltration μ ℱ
  have hcomplete:relativeCompletedFiltration μ 𝒢=𝒢:=relativeCompletedFiltration_idempotent μ ℱ
  obtain ⟨α,hα,hαm,hαend,hαB⟩:=L.exists_pieces
  obtain ⟨β,hβ,hβm,hβend,hβB⟩:=R.exists_pieces
  obtain ⟨ρ,hρ,hρm,hρend,hρQ⟩:=locally_martingale_exists_compact_stops μ ℱ
    (fun t ω=>L.driver t ω*R.driver t ω-C t ω)
    (fun ω=>by change L.driver ⟨0,le_rfl,hT.le⟩ ω*R.driver ⟨0,le_rfl,hT.le⟩ ω-C ⟨0,le_rfl,hT.le⟩ ω=0
               rw [L.driver_zero,R.driver_zero,hC0];ring) hC
  let σ:=fun n ω=>min (min (α n ω) (β n ω)) (ρ n ω)
  have hρG (n:ℕ):IsStoppingTime 𝒢 (fun ω=>(ρ n ω:WithTop (Icc (0:ℝ) d.T))):=
    fun t=>le_relativeCompletedFiltration μ ℱ t _ (hρ n t)
  have hσ (n:ℕ):IsStoppingTime 𝒢 (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [σ,WithTop.coe_min] using ((hα n).min (hβ n)).min (hρG n)
  have hσα (n:ℕ) (ω:Ω):σ n ω≤α n ω:=(min_le_left _ _).trans (min_le_left _ _)
  have hσβ (n:ℕ) (ω:Ω):σ n ω≤β n ω:=(min_le_left _ _).trans (min_le_right _ _)
  have hσρ (n:ℕ) (ω:Ω):σ n ω≤ρ n ω:=min_le_right _ _
  have hLUp:IsStronglyProgressive 𝒢 L.integrand:=fun t=>
    (L.integrand_progressive t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hRUp:IsStronglyProgressive 𝒢 R.integrand:=fun t=>
    (R.integrand_progressive t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hθm:=d.progressiveRealExtension_measurable hT.le ℱ L.density L.density_progressive
  have hηm:=d.progressiveRealExtension_measurable hT.le ℱ R.density R.density_progressive
  have hcm:=d.progressiveRealExtension_measurable hT.le ℱ c hc
  refine ⟨σ,hσ,?_,?_,?_⟩
  · filter_upwards [hαm,hβm,hρm] with ω h1 h2 h3
    exact (h1.min h2).min h3
  · filter_upwards [hαend,hβend,hρend] with ω h1 h2 h3
    obtain ⟨N,hN⟩:=h1
    obtain ⟨K,hK⟩:=h2
    obtain ⟨P,hP⟩:=h3
    refine ⟨max (max N K) P,fun n hn=>?_⟩
    change min (min (α n ω).1 (β n ω).1) (ρ n ω).1=d.T
    rw [hN n ((le_max_left N K).trans ((le_max_left (max N K) P).trans hn)),
      hK n ((le_max_right N K).trans ((le_max_left (max N K) P).trans hn)),
      hP n ((le_max_right (max N K) P).trans hn)]
    simp
  · intro n
    obtain ⟨J0,hJ0⟩:=hαB n
    obtain ⟨K0,hK0⟩:=hβB n
    obtain ⟨J,hJ⟩:=hJ0.exists_at_smaller_stop (hT:=hT) hcomplete
      L.driver_continuous (fun t=>(L.compensator_adapted t).mono (le_relativeCompletedFiltration μ ℱ t))
      L.compensator_continuous L.compensator_actual hLUp hθm (fun _ _=>L.density_nonnegative _ _)
      (hα n) (hσ n) (hσα n)
    obtain ⟨K,hK⟩:=hK0.exists_at_smaller_stop (hT:=hT) hcomplete
      R.driver_continuous (fun t=>(R.compensator_adapted t).mono (le_relativeCompletedFiltration μ ℱ t))
      R.compensator_continuous R.compensator_actual hRUp hηm (fun _ _=>R.density_nonnegative _ _)
      (hβ n) (hσ n) (hσβ n)
    have he (t:Icc (0:ℝ) d.T) (ω:Ω):min (min t (σ n ω)) (ρ n ω)=min t (σ n ω):=
      min_eq_left ((min_le_right _ _).trans (hσρ n ω))
    have hQs:=d.continuous_martingale_stopped hT μ 𝒢 _
      (martingale_relativeCompleted μ ℱ _ (hρQ n))
      (fun ω=>(((L.driver_continuous ω).comp (continuous_id.min continuous_const)).mul
        ((R.driver_continuous ω).comp (continuous_id.min continuous_const))).sub
        ((hCc ω).comp (continuous_id.min continuous_const))) (σ n) (hσ n)
    simp only [he] at hQs
    have hσm:=d.finite_stoppingTime_measurable 𝒢 (σ n) (hσ n)
    have hθsm:=d.stoppedBracketDensity_measurable _ hθm (σ n) hσm
    have hηsm:=d.stoppedBracketDensity_measurable _ hηm (σ n) hσm
    have hcsm:=d.stoppedBracketDensity_measurable _ hcm (σ n) hσm
    let Q:=fun t ω=>L.driver (min t (σ n ω)) ω*R.driver (min t (σ n ω)) ω-
      d.bracketDensityPrimitive (d.stoppedBracketDensity (d.progressiveRealExtension hT.le c) (σ n)) t ω
    have hQe (t:Icc (0:ℝ) d.T):
        (fun ω=>L.driver (min t (σ n ω)) ω*R.driver (min t (σ n ω)) ω-C (min t (σ n ω)) ω)=ᵐ[μ]Q t := by
      filter_upwards [hCe] with ω hω
      dsimp only [Q]
      rw [d.stoppedBracketDensity_primitive,hω]
    have hQm (t:Icc (0:ℝ) d.T):Measurable (Q t):=
      (((hJ.driver_martingale.stronglyAdapted t).mono (𝒢.le t)).measurable.mul
        ((hK.driver_martingale.stronglyAdapted t).mono (𝒢.le t)).measurable).sub
        (hcsm.stronglyMeasurable.integral_prod_left').measurable
    have hQa:StronglyAdapted 𝒢 Q := by
      have hh:=stronglyAdapted_relativeCompleted_of_ae μ 𝒢 Q hQm
        (fun t=>(hQs.stronglyAdapted t).aestronglyMeasurable.congr (hQe t))
      rwa [hcomplete] at hh
    have hQ:Martingale Q 𝒢 μ:=hQs.congr hQa hQe
    have hpos:∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),
        0≤d.stoppedBracketDensity (d.progressiveRealExtension hT.le L.density) (σ n) w.2 w.1 ∧
        0≤d.stoppedBracketDensity (d.progressiveRealExtension hT.le R.density) (σ n) w.2 w.1 ∧
        (d.stoppedBracketDensity (d.progressiveRealExtension hT.le c) (σ n) w.2 w.1)^2≤
          d.stoppedBracketDensity (d.progressiveRealExtension hT.le L.density) (σ n) w.2 w.1*
          d.stoppedBracketDensity (d.progressiveRealExtension hT.le R.density) (σ n) w.2 w.1 := by
      apply ae_of_all
      intro w
      classical
      by_cases hw:w.2∈Iic (σ n w.1).1
      · simpa only [stoppedBracketDensity,indicator_of_mem hw,progressiveRealExtension] using
          And.intro (L.density_nonnegative _ _) (And.intro (R.density_nonnegative _ _) (hPSD _ _))
      · simp only [stoppedBracketDensity,indicator_of_notMem hw,zero_pow (by decide:2≠0),zero_mul,le_refl,and_self]
    have hcross:=d.finiteBracketIntegrals_actual_cross_compensator hT μ 𝒢 _ _ _ _ _
      hJ.driver_martingale hK.driver_martingale hθsm hηsm hcsm
      hJ.density_integrable hK.density_integrable hpos hJ.driver_compensator hK.driver_compensator hQ
      hJ.driver_memLp hK.driver_memLp
      (fun ω=>(L.driver_continuous ω).comp (continuous_id.min continuous_const))
      (fun ω=>(R.driver_continuous ω).comp (continuous_id.min continuous_const))
      L.integrand R.integrand (fun t ω=>J ω t) (fun t ω=>K ω t)
      hLUp hRUp hJ.integral_property hK.integral_property hJ.integral_martingale hK.integral_martingale
    rw [hcomplete] at hcross
    exact ⟨J,K,hJ,hK,hcross.2⟩

end OriginalLSVCoefficientValues
end
end LSV
