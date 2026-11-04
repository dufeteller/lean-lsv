import LSV.UniformGridItoLinear
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

theorem integral_square_error_triangle {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y Z : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    (∫ ω,(X ω-Z ω)^2 ∂μ)≤2*(∫ ω,(X ω-Y ω)^2 ∂μ)+2*(∫ ω,(Y ω-Z ω)^2 ∂μ) := by
  have hXY : Integrable (fun ω => (X ω-Y ω)^2) μ := (hX.sub hY).integrable_sq
  have hYZ : Integrable (fun ω => (Y ω-Z ω)^2) μ := (hY.sub hZ).integrable_sq
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hXY.const_mul 2) (hYZ.const_mul 2)]
  apply integral_mono (hX.sub hZ).integrable_sq ((hXY.const_mul 2).add (hYZ.const_mul 2))
  intro ω
  change (X ω-Z ω)^2≤2*(X ω-Y ω)^2+2*(Y ω-Z ω)^2
  nlinarith [sq_nonneg (X ω-2*Y ω+Z ω)]

/-- L2 martingale energy is nondecreasing. This gives an error bound
uniform in deterministic times from a terminal-time approximation. -/
theorem martingale_square_integral_mono {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ) (hM2 : ∀ t,MemLp (M t) 2 μ)
    (s t : ι) (hst : s≤t) : (∫ ω,(M s ω)^2 ∂μ)≤∫ ω,(M t ω)^2 ∂μ := by
  have hi : Integrable (fun ω => ‖M t ω‖^(2:ℝ)) μ := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using (hM2 t).integrable_sq
  have he := integral_norm_condExp_rpow_le (m:=ℱ s) (by norm_num : (1:ℝ)≤2) hi
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at he
  have hh : (∫ ω,(condExp (ℱ s) μ (M t) ω)^2 ∂μ)=∫ ω,(M s ω)^2 ∂μ :=
    integral_congr_ae ((hM.condExp_ae_eq hst).mono (fun ω hω => congrArg (fun x : ℝ => x^2) hω))
  rwa [hh] at he

namespace OriginalLSVCoefficientValues

/-- Every bounded adapted approximation converging in time-law energy
approximates the same completed integral. The error bound holds at all
times with a single sequence tending to zero; no integral convergence is
assumed for the new approximants. -/
theorem IsUniformGridItoIntegral.uniform_approximation_error
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F J) (hJM : Martingale J ℱ μ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (H : ℕ → ℕ → Ω → ℝ) (C : ℕ → ℝ) (hC : ∀ n,0≤C n)
    (hHa : ∀ n k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H n k))
    (hHb : ∀ n k ω,|H n k ω|≤C n)
    (hHe : Tendsto (fun n => ∫ ω,(∫ s in Ioc 0 d.T,(d.uniformStepField n (H n) s ω-F s ω)^2) ∂μ)
      atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ,(∀ n,0≤r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n t,(∫ ω,(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n)
        (H n) (n+1) t ω-J t ω)^2 ∂μ)≤r n := by
  obtain ⟨G,D,hD,hGa,hGb,hGe,hGl⟩ := hJ.approximation
  obtain ⟨CF,hF⟩ := hJ.integrand_bounded
  let I := fun n => elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (G n) (n+1)
  let S := fun n => elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n+1)
  let eH := fun n => ∫ ω,(∫ s in Ioc 0 d.T,(d.uniformStepField n (H n) s ω-F s ω)^2) ∂μ
  let eG := fun n => ∫ ω,(∫ s in Ioc 0 d.T,(d.uniformStepField n (G n) s ω-F s ω)^2) ∂μ
  let tT : Icc (0:ℝ) d.T := ⟨d.T,⟨hT.le,le_rfl⟩⟩
  let r := fun n => 4*eH n+4*eG n+2*(∫ ω,(I n tT ω-J tT ω)^2 ∂μ)
  have hI (n t) : MemLp (I n t) 2 μ := elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
    (fun k _ => ((hGa n k).mono (ℱ.le _)).aestronglyMeasurable) (D n) (fun k _ => hGb n k) t
  have hS (n t) : MemLp (S n t) 2 μ := elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
    (fun k _ => ((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) (C n) (fun k _ => hHb n k) t
  have hIM (n) : Martingale (I n) ℱ μ := elementaryMartingaleProcess_martingale μ ℱ W hW hW2 _
    (d.scalarNormalizationGrid_monotone hT n) _ (hGa n) (D n) (hGb n) (n+1)
  refine ⟨r,?_,?_,?_⟩
  · intro n
    dsimp [r,eH,eG]
    positivity
  · simpa only [mul_zero,add_zero] using ((hHe.const_mul 4).add (hGe.const_mul 4)).add ((hGl tT).const_mul 2)
  · intro n t
    have he := integral_square_error_triangle μ (S n t) (I n t) (J t) (hS n t) (hI n t) (hJ.integral_memLp t)
    have hd := d.uniformStepProcess_difference_energy_bound hT μ ℱ W hW hQ hW2 n
      (H n) (G n) (hHa n) (hGa n) (C n) (D n) (hC n) (hD n) (hHb n) (hGb n)
      F hJ.integrand_measurable CF hF t
    have hr := martingale_square_integral_mono μ ℱ (fun t ω => I n t ω-J t ω)
      ((hIM n).sub hJM) (fun t => (hI n t).sub (hJ.integral_memLp t)) t tT t.2.2
    change (∫ ω,(S n t ω-J t ω)^2 ∂μ)≤r n
    change (∫ ω,(S n t ω-I n t ω)^2 ∂μ)≤2*eH n+2*eG n at hd
    dsimp only [r]
    linarith

end OriginalLSVCoefficientValues
end
end LSV
