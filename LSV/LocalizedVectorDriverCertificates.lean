import LSV.LocalizedVectorBracketPieces
import LSV.LocalizedBracketPieceGluing

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The original finite stopped-driver certificates retained by the
local integral construction. No property of the inverse integral is assumed. -/
structure FiniteBracketDriverOnStops
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (θ:ℝ→Ω→ℝ)
    (σ:ℕ→Ω→Icc (0:ℝ) d.T) : Prop where
  driver_martingale : ∀n,Martingale (fun t ω=>M (min t (σ n ω)) ω) ℱ μ
  driver_memLp : ∀n t,MemLp (fun ω=>M (min t (σ n ω)) ω) 2 μ
  density_integrable : ∀n,Integrable (fun w:Ω×ℝ=>d.stoppedBracketDensity θ (σ n) w.2 w.1)
    (μ.prod (volume.restrict (Ioc 0 d.T)))
  driver_compensator : ∀n,Martingale (fun t ω=>(M (min t (σ n ω)) ω)^2-
    d.bracketDensityPrimitive (d.stoppedBracketDensity θ (σ n)) t ω) ℱ μ

/-- The vector construction retains the original stopped-driver facts on
exactly the same stopping times used for its two continuous integrals. -/
theorem local_vector_exists_continuous_integrals_with_driver_certificates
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
      ∃J K:Ω→C(Icc (0:ℝ) d.T,ℝ),
        d.LocalBracketIntegralOnStops hT.le μ (relativeCompletedFiltration μ ℱ) L.driver
          (d.progressiveRealExtension hT.le L.integrand) (d.progressiveRealExtension hT.le L.density) σ J ∧
        d.LocalBracketIntegralOnStops hT.le μ (relativeCompletedFiltration μ ℱ) R.driver
          (d.progressiveRealExtension hT.le R.integrand) (d.progressiveRealExtension hT.le R.density) σ K ∧
        d.FiniteBracketDriverOnStops hT.le μ (relativeCompletedFiltration μ ℱ) L.driver
          (d.progressiveRealExtension hT.le L.density) σ ∧
        d.FiniteBracketDriverOnStops hT.le μ (relativeCompletedFiltration μ ℱ) R.driver
          (d.progressiveRealExtension hT.le R.density) σ ∧
        ∀n,Martingale (fun t ω=>J ω (min t (σ n ω))*K ω (min t (σ n ω))-
          (∫s in Ioc 0 t.1,d.progressiveRealExtension hT.le L.integrand s ω*
            d.progressiveRealExtension hT.le R.integrand s ω*
            d.stoppedBracketDensity (d.progressiveRealExtension hT.le c) (σ n) s ω))
          (relativeCompletedFiltration μ ℱ) μ := by
  obtain ⟨σ,hσ,hσm,hσend,hex⟩:=d.local_vector_exists_common_integral_pieces hT μ ℱ L R C c
    hCc hC0 hc hCe hC hPSD
  choose Jn Kn hJn hKn hCQ using hex
  let 𝒢:=relativeCompletedFiltration μ ℱ
  have hcomplete:relativeCompletedFiltration μ 𝒢=𝒢:=relativeCompletedFiltration_idempotent μ ℱ
  have hLU:IsStronglyProgressive 𝒢 L.integrand:=fun t=>
    (L.integrand_progressive t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hRU:IsStronglyProgressive 𝒢 R.integrand:=fun t=>
    (R.integrand_progressive t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  obtain ⟨J,hJ,hJe⟩:=d.prepared_integral_pieces_glue hT μ 𝒢 hcomplete L.driver L.integrand
    (d.progressiveRealExtension hT.le L.density) L.driver_continuous hLU
    (d.progressiveRealExtension_measurable hT.le ℱ L.density L.density_progressive)
    (fun _ _=>L.density_nonnegative _ _) σ hσ hσm hσend Jn hJn
  obtain ⟨K,hK,hKe⟩:=d.prepared_integral_pieces_glue hT μ 𝒢 hcomplete R.driver R.integrand
    (d.progressiveRealExtension hT.le R.density) R.driver_continuous hRU
    (d.progressiveRealExtension_measurable hT.le ℱ R.density R.density_progressive)
    (fun _ _=>R.density_nonnegative _ _) σ hσ hσm hσend Kn hKn
  refine ⟨σ,hσ,hσm,hσend,J,K,hJ,hK,
    ⟨fun n=>(hJn n).driver_martingale,fun n=>(hJn n).driver_memLp,
      fun n=>(hJn n).density_integrable,fun n=>(hJn n).driver_compensator⟩,
    ⟨fun n=>(hKn n).driver_martingale,fun n=>(hKn n).driver_memLp,
      fun n=>(hKn n).density_integrable,fun n=>(hKn n).driver_compensator⟩,?_⟩
  intro n
  have hCa:StronglyAdapted 𝒢 (fun t ω=>∫s in Ioc 0 t.1,
      d.progressiveRealExtension hT.le L.integrand s ω*
      d.progressiveRealExtension hT.le R.integrand s ω*
      d.stoppedBracketDensity (d.progressiveRealExtension hT.le c) (σ n) s ω) := by
    intro t
    convert (((hJn n).integral_martingale.stronglyAdapted t).mul
      ((hKn n).integral_martingale.stronglyAdapted t)).sub ((hCQ n).stronglyAdapted t) using 1
    funext ω;dsimp only [Pi.sub_apply,Pi.mul_apply];ring
  apply (hCQ n).congr (fun t=>((hJ.integral_martingale n).stronglyAdapted t).mul
    ((hK.integral_martingale n).stronglyAdapted t) |>.sub (hCa t))
  intro t
  filter_upwards [hJe,hKe] with ω h1 h2
  dsimp only [Pi.sub_apply,Pi.mul_apply]
  rw [h1 n t,h2 n t]

end OriginalLSVCoefficientValues
end
end LSV
