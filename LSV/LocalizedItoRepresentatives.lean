import LSV.LocalizedProgressiveIntegralConstruction
import LSV.ContinuousPathReconstruction

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- The relative augmentation adds no further information on repetition. -/
theorem relativeAeSigma_idempotent {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (m : MeasurableSpace Ω) :
    @relativeAeSigma Ω mΩ μ (@relativeAeSigma Ω mΩ μ m)=@relativeAeSigma Ω mΩ μ m := by
  apply le_antisymm
  · rintro s ⟨hs,u,⟨hu,v,hv,huv⟩,hsu⟩
    exact ⟨hs,v,hv,hsu.trans huv⟩
  · exact @le_relativeAeSigma Ω mΩ μ _ (@relativeAeSigma_le Ω mΩ μ m)

theorem relativeCompletedFiltration_idempotent {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) :
    relativeCompletedFiltration μ (relativeCompletedFiltration μ ℱ)=relativeCompletedFiltration μ ℱ := by
  apply Filtration.ext
  funext t
  exact relativeAeSigma_idempotent μ (ℱ t)

namespace OriginalLSVCoefficientValues

theorem IsUniformGridItoIntegral.mono_filtration
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ 𝒢 : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F : ℝ→Ω→ℝ} {J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsUniformGridItoIntegral hT μ ℱ W F J) (hle : ∀t,ℱ t≤𝒢 t) :
    d.IsUniformGridItoIntegral hT μ 𝒢 W F J := by
  obtain ⟨H,C,hC,hHa,hHb,he,hL⟩:=hJ.approximation
  exact ⟨hJ.integrand_measurable,hJ.integrand_bounded,hJ.integral_memLp,
    H,C,hC,fun n k=>(hHa n k).mono (hle _),hHb,he,hL⟩

theorem IsUniformGridItoIntegral.congr_integral
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F : ℝ→Ω→ℝ} {J K : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsUniformGridItoIntegral hT μ ℱ W F J) (he : ∀t,J t=ᵐ[μ]K t) :
    d.IsUniformGridItoIntegral hT μ ℱ W F K := by
  obtain ⟨H,C,hC,hHa,hHb,hE,hL⟩:=hJ.approximation
  refine ⟨hJ.integrand_measurable,hJ.integrand_bounded,fun t=>(hJ.integral_memLp t).ae_eq (he t),
    H,C,hC,hHa,hHb,hE,?_⟩
  intro t
  have hi (n : ℕ) : (∫ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n) (H n) (n+1) t ω-K t ω)^2 ∂μ)=
      ∫ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n) (H n) (n+1) t ω-J t ω)^2 ∂μ :=
    integral_congr_ae ((he t).mono (fun ω hω=>by dsimp; rw [hω]))
  simpa only [hi] using hL t

/-- A continuous version is constructed from the actual elementary sums,
not postulated for the stochastic integral. -/
theorem IsUniformGridItoIntegral.exists_continuous_version
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F : ℝ→Ω→ℝ} {J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F J)
    (hW : Martingale W ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (hWc : ∀ω,Continuous (W · ω)) :
    ∃K : Icc (0:ℝ) d.T→Ω→ℝ,Martingale K ℱ μ ∧
      (∀ᵐω∂μ,Continuous (K · ω)) ∧ d.IsUniformGridItoIntegral hT.le μ ℱ W F K := by
  obtain ⟨H,C,hC,hHa,hHb,hE,hL⟩:=hJ.approximation
  let S:=fun n=>elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n+1)
  have hS2 (n t) : MemLp (S n t) 2 μ:=elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
    (fun k _=>((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) (C n) (fun k _=>hHb n k) t
  let tT:Icc (0:ℝ) d.T:=⟨d.T,hT.le,le_rfl⟩
  obtain ⟨K,hKM,hKc,hK2,hKL⟩:=continuous_martingale_limit_of_terminal_L2_limit μ ℱ S
    (fun n=>elementaryMartingaleProcess_martingale μ ℱ W hW hW2 _
      (d.scalarNormalizationGrid_monotone hT n) _ (hHa n) (C n) (hHb n) (n+1)) hS2
    (fun n=>elementaryMartingaleProcess_continuous W hWc _ _ _) tT (fun t=>t.2.2)
    (d.scalarNormalizationGrid hT.le) (fun n=>n+1) (d.scalarNormalizationGrid_monotone hT)
    (d.scalarNormalizationGrid_end hT) (d.scalarNormalizationGrid_approximates hT)
    ((hJ.integral_memLp tT).toLp (J tT))
    (tendsto_toLp_of_square_error μ (fun n=>S n tT) (J tT) (fun n=>hS2 n tT)
      (hJ.integral_memLp tT) (hL tT))
  exact ⟨K,hKM,hKc,⟨hJ.integrand_measurable,hJ.integrand_bounded,hK2,H,C,hC,hHa,hHb,hE,hKL⟩⟩

/-- A measurable path-valued version of a bounded integral is adapted to the
explicit relative augmentation and continuous at every sample. -/
theorem IsUniformGridItoIntegral.exists_continuous_path_version
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F : ℝ→Ω→ℝ} {J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F J)
    (hW : Martingale W ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (hWc : ∀ω,Continuous (W · ω)) :
    ∃B : Ω→C(Icc (0:ℝ) d.T,ℝ),Measurable B ∧
      Martingale (fun t ω=>B ω t) (relativeCompletedFiltration μ ℱ) μ ∧
      d.IsUniformGridItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W F (fun t ω=>B ω t) := by
  obtain ⟨K,hKM,hKc,hKI⟩:=hJ.exists_continuous_version (hT:=hT) hW hW2 hWc
  obtain ⟨B,hBm,hBe⟩:=exists_measurable_continuous_path_version μ d.T K
    (fun t=>((hKM.stronglyAdapted t).mono (ℱ.le t)).measurable) hKc
  have hBa : StronglyAdapted (relativeCompletedFiltration μ ℱ) (fun t ω=>B ω t) := by
    apply stronglyAdapted_relativeCompleted_of_ae μ ℱ _ (fun t=>(ContinuousMap.measurable_eval t).comp hBm)
    intro t
    exact (hKM.stronglyAdapted t).aestronglyMeasurable.congr (hBe.mono (fun ω hω=>(hω t).symm))
  have he (t) : K t=ᵐ[μ](fun ω=>B ω t):=hBe.mono (fun ω hω=>(hω t).symm)
  exact ⟨B,hBm,(martingale_relativeCompleted μ ℱ K hKM).congr hBa he,
    (hKI.mono_filtration (le_relativeCompletedFiltration μ ℱ)).congr_integral he⟩

end OriginalLSVCoefficientValues
end
end LSV
