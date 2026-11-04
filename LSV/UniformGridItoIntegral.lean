import LSV.BoundedTimeLawEnergy
import LSV.ElementaryIntegralCompensator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Itô integration by L2 completion of bounded predictable step fields on
the uniform grids. Bounds for the approximants may depend on n. This predicate
requires BOTH convergence of integrands in dt dμ and convergence of their
actual stochastic sums; it does not postulate an SDE or a stochastic integral.
Uniqueness of this completion is proved below. The coefficient data enter
only through the time horizon and its uniform grids. -/
structure IsUniformGridItoIntegral (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (F : ℝ → Ω → ℝ)
    (J : Icc (0:ℝ) d.T → Ω → ℝ) : Prop where
  integrand_measurable : Measurable (fun p : ℝ × Ω => F p.1 p.2)
  integrand_bounded : ∃ C : ℝ,∀ s ω,|F s ω|≤C
  integral_memLp : ∀ t,MemLp (J t) 2 μ
  approximation : ∃ (H : ℕ → ℕ → Ω → ℝ) (C : ℕ → ℝ),
    (∀ n,0≤C n) ∧
    (∀ n k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT n k)] (H n k)) ∧
    (∀ n k ω,|H n k ω|≤C n) ∧
    Tendsto (fun n => ∫ ω,(∫ s in Ioc 0 d.T,(d.uniformStepField n (H n) s ω-F s ω)^2) ∂μ)
      atTop (𝓝 0) ∧
    (∀ t,Tendsto (fun n => ∫ ω,
      (elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n) (H n) (n+1) t ω-J t ω)^2 ∂μ)
      atTop (𝓝 0))

theorem uniformStepProcess_difference_energy_bound
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (n : ℕ) (H G : ℕ → Ω → ℝ)
    (hH : ∀ k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H k))
    (hG : ∀ k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (G k))
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hbH : ∀ k ω,|H k ω|≤C) (hbG : ∀ k ω,|G k ω|≤D)
    (F : ℝ → Ω → ℝ) (hF : Measurable (fun p : ℝ × Ω => F p.1 p.2))
    (E : ℝ) (hbF : ∀ s ω,|F s ω|≤E) (t : Icc (0:ℝ) d.T) :
    (∫ ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) H (n+1) t ω-
      elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) G (n+1) t ω)^2 ∂μ)≤
      2*(∫ ω,(∫ s in Ioc 0 d.T,(d.uniformStepField n H s ω-F s ω)^2) ∂μ)+
      2*(∫ ω,(∫ s in Ioc 0 d.T,(d.uniformStepField n G s ω-F s ω)^2) ∂μ) := by
  have hd (ω) : elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) H (n+1) t ω-
      elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) G (n+1) t ω=
      elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (fun k ω => H k ω-G k ω) (n+1) t ω := by
    simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,sub_mul,Finset.sum_sub_distrib]
  simp_rw [hd]
  apply (d.uniformStepProcess_L2_bound hT μ ℱ W hW hQ hW2 n _
    (fun k => (hH k).sub (hG k)) (C+D) (add_nonneg hC hD)
    (fun k ω => (abs_sub _ _).trans (add_le_add (hbH k ω) (hbG k ω))) t).trans
  exact bounded_time_law_square_triangle μ d.T hT.le
    (d.uniformStepField n H) (d.uniformStepField n G) F
    (d.uniformStepField_measurable n H (fun k => ((hH k).mono (ℱ.le _)).measurable))
    (d.uniformStepField_measurable n G (fun k => ((hG k).mono (ℱ.le _)).measurable)) hF
    C D E (fun _ => hbH _) (fun _ => hbG _) hbF

/-- The L2 completion is independent of ALL bounded adapted approximants
on these uniform grids, not just the normalization sequence used in LSV. -/
theorem IsUniformGridItoIntegral.unique
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J K : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsUniformGridItoIntegral hT.le μ ℱ W F K)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) : J t=ᵐ[μ] K t := by
  obtain ⟨H,C,hC,hHa,hHb,hHe,hHl⟩ := hJ.approximation
  obtain ⟨G,D,hD,hGa,hGb,hGe,hGl⟩ := hK.approximation
  obtain ⟨E,hE⟩ := hJ.integrand_bounded
  let X := fun n => elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n+1) t
  let Y := fun n => elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (G n) (n+1) t
  have hX (n) : MemLp (X n) 2 μ := elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
    (fun k _ => ((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) (C n) (fun k _ => hHb n k) t
  have hY (n) : MemLp (Y n) 2 μ := elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
    (fun k _ => ((hGa n k).mono (ℱ.le _)).aestronglyMeasurable) (D n) (fun k _ => hGb n k) t
  have he : Tendsto (fun n => ∫ ω,(X n ω-Y n ω)^2 ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun ω => sq_nonneg _))
      (fun n => d.uniformStepProcess_difference_energy_bound hT μ ℱ W hW hQ hW2 n
        (H n) (G n) (hHa n) (hGa n) (C n) (D n) (hC n) (hD n) (hHb n) (hGb n)
        F hJ.integrand_measurable E hE t)
    simpa only [mul_zero,add_zero] using (hHe.const_mul 2).add (hGe.const_mul 2)
  have hl := L2_limit_unique_of_cross_error μ X Y hX hY
    ((hJ.integral_memLp t).toLp (J t)) ((hK.integral_memLp t).toLp (K t))
    (tendsto_toLp_of_square_error μ X (J t) hX (hJ.integral_memLp t) (hHl t))
    (tendsto_toLp_of_square_error μ Y (K t) hY (hK.integral_memLp t) (hGl t)) he
  filter_upwards [(hJ.integral_memLp t).coeFn_toLp,(hK.integral_memLp t).coeFn_toLp] with ω hωJ hωK
  rw [← hωJ,← hωK,hl]

/-- Continuous versions agree simultaneously at all times, outside one
null set. This is stronger than an exceptional set depending on t. -/
theorem IsUniformGridItoIntegral.unique_continuous
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J K : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsUniformGridItoIntegral hT.le μ ℱ W F K)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (hcJ : ∀ᵐ ω ∂μ,Continuous (fun t => J t ω))
    (hcK : ∀ᵐ ω ∂μ,Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂μ,∀ t,J t ω=K t ω := by
  obtain ⟨S,hSc,hSd⟩ := TopologicalSpace.exists_countable_dense (Icc (0:ℝ) d.T)
  letI : Countable S := hSc.to_subtype
  have he : ∀ᵐ ω ∂μ,∀ t : S,J t.1 ω=K t.1 ω :=
    ae_all_iff.mpr (fun t => hJ.unique (hT:=hT) hK hW hQ hW2 t.1)
  filter_upwards [he,hcJ,hcK] with ω hω hj hk
  have hh : EqOn (fun t => J t ω) (fun t => K t ω) S := fun t ht => hω ⟨t,ht⟩
  exact fun t => hh.closure hj hk (hSd t)

end OriginalLSVCoefficientValues
end
end LSV
