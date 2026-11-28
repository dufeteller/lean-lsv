import LSV.UniformGridItoLinear
import LSV.DoobL2Continuous
import LSV.ScalarNormalizedMartingaleLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- An adapted version of the completed integral is a martingale. This is
deduced from its actual elementary sums, not included in the definition of
the integral. -/
theorem IsUniformGridItoIntegral.martingale
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F J)
    (ha : StronglyAdapted ℱ J) (hW : Martingale W ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) : Martingale J ℱ μ := by
  obtain ⟨H,C,hC,hHa,hHb,hHe,hHl⟩ := hJ.approximation
  let X := fun n => elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n+1)
  have hXM (n) : Martingale (X n) ℱ μ := elementaryMartingaleProcess_martingale μ ℱ W hW hW2
    _ (d.scalarNormalizationGrid_monotone hT n) _ (hHa n) (C n) (hHb n) (n+1)
  have hX2 (n t) : MemLp (X n t) 2 μ := elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
    (fun k _ => ((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) (C n) (fun k _ => hHb n k) t
  obtain ⟨I,hIM,he,hI2,hIl⟩ := martingale_representative_of_L2_limit μ ℱ X hXM hX2
    (fun t => (hJ.integral_memLp t).toLp (J t))
    (fun t => tendsto_toLp_of_square_error μ (fun n => X n t) (J t)
      (fun n => hX2 n t) (hJ.integral_memLp t) (hHl t))
  exact hIM.congr ha (fun t => (he t).trans (hJ.integral_memLp t).coeFn_toLp)

/-- The maximum over every prefix [0,t] of the actual completed integral
has square expectation at most four times its integrand energy. The maximum
is represented by the uniform norm of the stopped continuous trajectory. -/
theorem IsUniformGridItoIntegral.maximal_energy
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F (fun t ω => J ω t))
    (hJm : Measurable J) (ha : StronglyAdapted ℱ (fun t ω => J ω t))
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    Integrable (fun ω => ‖scalarStoppedPath t (J ω)‖^2) μ ∧
      (∫ ω,‖scalarStoppedPath t (J ω)‖^2 ∂μ)≤
        4*(∫ ω,(∫ s in Ioc 0 t.1,(F s ω)^2) ∂μ) := by
  letI : Nonempty (Icc (0:ℝ) d.T) := ⟨⟨0,le_rfl,hT.le⟩⟩
  have hM := hJ.martingale (hT:=hT) ha hW hW2
  have hs := continuous_martingale_square_maximal μ ℱ
    (fun ω => scalarStoppedPath t (J ω))
    ((scalarStoppedPath_continuous t).measurable.comp hJm)
    (martingale_deterministic_stop μ ℱ (fun t ω => J ω t) hM t)
    (fun s => hJ.integral_memLp (min s t)) ⟨d.T,hT.le,le_rfl⟩
    (d.scalarNormalizationGrid hT.le) (fun n => n+1)
    (d.scalarNormalizationGrid_monotone hT) (d.scalarNormalizationGrid_end hT)
    (d.scalarNormalizationGrid_approximates hT)
  have ht : min (⟨d.T,hT.le,le_rfl⟩ : Icc (0:ℝ) d.T) t=t := min_eq_right t.2.2
  simp only [scalarStoppedPath_apply,ht] at hs
  rw [hJ.isometry (hT:=hT) hW hQ hW2 t] at hs
  exact hs

/-- Maximal difference estimate for two completed integrals against the
same Brownian motion, with no independent maximal-integrability assumption. -/
theorem IsUniformGridItoIntegral.difference_maximal_energy
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F (fun t ω => J ω t))
    (hK : d.IsUniformGridItoIntegral hT.le μ ℱ W G (fun t ω => K ω t))
    (hJm : Measurable J) (hKm : Measurable K)
    (hJa : StronglyAdapted ℱ (fun t ω => J ω t))
    (hKa : StronglyAdapted ℱ (fun t ω => K ω t))
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    Integrable (fun ω => ‖scalarStoppedPath t (J ω-K ω)‖^2) μ ∧
      (∫ ω,‖scalarStoppedPath t (J ω-K ω)‖^2 ∂μ)≤
        4*(∫ ω,(∫ s in Ioc 0 t.1,(F s ω-G s ω)^2) ∂μ) := by
  exact (hJ.sub hK hW2).maximal_energy (hT:=hT)
    (J:=fun ω => J ω-K ω) (hJm.sub hKm) (hJa.sub hKa) hW hQ hW2 t

/-- The stochastic-integral residual is small uniformly in time whenever
the integrand difference has small energy. Both integrals use the same driver. -/
theorem IsUniformGridItoIntegral.difference_maximal_probability
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F (fun t ω => J ω t))
    (hK : d.IsUniformGridItoIntegral hT.le μ ℱ W G (fun t ω => K ω t))
    (hJm : Measurable J) (hKm : Measurable K)
    (hJa : StronglyAdapted ℱ (fun t ω => J ω t))
    (hKa : StronglyAdapted ℱ (fun t ω => K ω t))
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T)
    (ε : ℝ) (hε : 0 < ε) :
    ε^2 * μ.real {ω | ε ≤ ‖scalarStoppedPath t (J ω-K ω)‖} ≤
      4*(∫ ω,(∫ s in Ioc 0 t.1,(F s ω-G s ω)^2) ∂μ) := by
  obtain ⟨hi, hb⟩ := hJ.difference_maximal_energy (hT:=hT) hK
    hJm hKm hJa hKa hW hQ hW2 t
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ω => sq_nonneg ‖scalarStoppedPath t (J ω-K ω)‖)) hi (ε^2)
  have he : {ω | ε^2 ≤ ‖scalarStoppedPath t (J ω-K ω)‖^2} =
      {ω | ε ≤ ‖scalarStoppedPath t (J ω-K ω)‖} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      nlinarith [norm_nonneg (scalarStoppedPath t (J ω-K ω))]
    · intro h
      exact pow_le_pow_left₀ hε.le h 2
  rw [he] at hm
  exact hm.trans hb

end OriginalLSVCoefficientValues
end
end LSV
