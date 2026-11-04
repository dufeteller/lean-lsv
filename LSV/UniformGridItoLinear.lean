import LSV.UniformGridItoIsometry
import LSV.L2FourthMomentLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Linearity of the completed Itô integral, proved on the same actual
predictable approximants. No linearity is included as an axiom or premise. -/
theorem IsUniformGridItoIntegral.sub
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT μ ℱ W F J)
    (hK : d.IsUniformGridItoIntegral hT μ ℱ W G K)
    (hW2 : ∀ t,MemLp (W t) 2 μ) :
    d.IsUniformGridItoIntegral hT μ ℱ W (fun s ω => F s ω-G s ω) (fun t ω => J t ω-K t ω) := by
  obtain ⟨H,C,hC,hHa,hHb,hHe,hHl⟩ := hJ.approximation
  obtain ⟨I,D,hD,hIa,hIb,hIe,hIl⟩ := hK.approximation
  obtain ⟨CF,hF⟩ := hJ.integrand_bounded
  obtain ⟨CG,hG⟩ := hK.integrand_bounded
  refine ⟨hJ.integrand_measurable.sub hK.integrand_measurable,
    ⟨CF+CG,fun s ω => (abs_sub _ _).trans (add_le_add (hF s ω) (hG s ω))⟩,
    fun t => (hJ.integral_memLp t).sub (hK.integral_memLp t),?_⟩
  refine ⟨fun n k ω => H n k ω-I n k ω,fun n => C n+D n,
    fun n => add_nonneg (hC n) (hD n),fun n k => (hHa n k).sub (hIa n k),
    fun n k ω => (abs_sub _ _).trans (add_le_add (hHb n k ω) (hIb n k ω)),?_,?_⟩
  · let ν := μ.prod (volume.restrict (Ioc 0 d.T))
    let X := fun n (p : Ω × ℝ) => d.uniformStepField n (H n) p.2 p.1
    let Y := fun n (p : Ω × ℝ) => d.uniformStepField n (I n) p.2 p.1
    let U := fun p : Ω × ℝ => F p.2 p.1
    let V := fun p : Ω × ℝ => G p.2 p.1
    have hX (n) : MemLp (X n) 2 ν := by
      apply (memLp_const (C n)).mono'
        ((d.uniformStepField_measurable n (H n) (fun k => ((hHa n k).mono (ℱ.le _)).measurable)).comp
          measurable_swap).aestronglyMeasurable
      exact ae_of_all _ (fun p => hHb n _ p.1)
    have hY (n) : MemLp (Y n) 2 ν := by
      apply (memLp_const (D n)).mono'
        ((d.uniformStepField_measurable n (I n) (fun k => ((hIa n k).mono (ℱ.le _)).measurable)).comp
          measurable_swap).aestronglyMeasurable
      exact ae_of_all _ (fun p => hIb n _ p.1)
    have hU : MemLp U 2 ν := (memLp_const CF).mono'
      (hJ.integrand_measurable.comp measurable_swap).aestronglyMeasurable (ae_of_all _ (fun p => hF p.2 p.1))
    have hV : MemLp V 2 ν := (memLp_const CG).mono'
      (hK.integrand_measurable.comp measurable_swap).aestronglyMeasurable (ae_of_all _ (fun p => hG p.2 p.1))
    have heX (n) : (∫ p,(X n p-U p)^2 ∂ν)=
        ∫ ω,(∫ s in Ioc 0 d.T,(d.uniformStepField n (H n) s ω-F s ω)^2) ∂μ :=
      integral_prod _ ((hX n).sub hU).integrable_sq
    have heY (n) : (∫ p,(Y n p-V p)^2 ∂ν)=
        ∫ ω,(∫ s in Ioc 0 d.T,(d.uniformStepField n (I n) s ω-G s ω)^2) ∂μ :=
      integral_prod _ ((hY n).sub hV).integrable_sq
    have he := L2_limit_sub ν X Y U V hX hY hU hV
      (by simpa only [heX] using hHe) (by simpa only [heY] using hIe)
    have heq (n) : (∫ p,((X n p-Y n p)-(U p-V p))^2 ∂ν)=
        ∫ ω,(∫ s in Ioc 0 d.T,
          (d.uniformStepField n (fun k ω => H n k ω-I n k ω) s ω-(F s ω-G s ω))^2) ∂μ :=
      integral_prod _ (((hX n).sub (hY n)).sub (hU.sub hV)).integrable_sq
    simpa only [heq] using he
  · intro t
    let X := fun n => elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n) (H n) (n+1) t
    let Y := fun n => elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n) (I n) (n+1) t
    have hX (n) : MemLp (X n) 2 μ := elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
      (fun k _ => ((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) (C n) (fun k _ => hHb n k) t
    have hY (n) : MemLp (Y n) 2 μ := elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
      (fun k _ => ((hIa n k).mono (ℱ.le _)).aestronglyMeasurable) (D n) (fun k _ => hIb n k) t
    have he := L2_limit_sub μ X Y (J t) (K t) hX hY
      (hJ.integral_memLp t) (hK.integral_memLp t) (hHl t) (hIl t)
    have heq (n ω) : elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n)
        (fun k ω => H n k ω-I n k ω) (n+1) t ω=X n ω-Y n ω := by
      simp only [X,Y,elementaryMartingaleProcess,elementaryMartingaleSegment,sub_mul,Finset.sum_sub_distrib]
    simpa only [heq] using he

/-- Exact mean-square difference estimate for two completed integrals
against the same Brownian motion. -/
theorem IsUniformGridItoIntegral.difference_isometry
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsUniformGridItoIntegral hT.le μ ℱ W G K)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    (∫ ω,(J t ω-K t ω)^2 ∂μ)=∫ ω,(∫ s in Ioc 0 t.1,(F s ω-G s ω)^2) ∂μ :=
  (hJ.sub hK hW2).isometry (hT:=hT) hW hQ hW2 t

end OriginalLSVCoefficientValues
end
end LSV
