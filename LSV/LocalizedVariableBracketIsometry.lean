import LSV.LocalizedVariableBracketContinuous

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Subtraction is continuous in the concrete mean-square error. -/
theorem L2_square_error_sub_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : ℕ→Ω→ℝ) (U V : Ω→ℝ)
    (hX : ∀n,MemLp (X n) 2 μ) (hY : ∀n,MemLp (Y n) 2 μ)
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (heX : Tendsto (fun n=>∫ω,(X n ω-U ω)^2 ∂μ) atTop (𝓝 0))
    (heY : Tendsto (fun n=>∫ω,(Y n ω-V ω)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ω,((X n ω-Y n ω)-(U ω-V ω))^2 ∂μ) atTop (𝓝 0) := by
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>sq_nonneg _)) _
    (by simpa only [mul_zero,add_zero] using (heX.const_mul 2).add (heY.const_mul 2))
  intro n
  have hi:Integrable (fun ω=>(X n ω-U ω)^2) μ:=((hX n).sub hU).integrable_sq
  have hj:Integrable (fun ω=>(Y n ω-V ω)^2) μ:=((hY n).sub hV).integrable_sq
  rw [←integral_const_mul,←integral_const_mul,←integral_add (hi.const_mul 2) (hj.const_mul 2)]
  apply integral_mono (((hX n).sub (hY n)).sub (hU.sub hV)).integrable_sq
    ((hi.const_mul 2).add (hj.const_mul 2))
  intro ω
  change ((X n ω-Y n ω)-(U ω-V ω))^2≤2*(X n ω-U ω)^2+2*(Y n ω-V ω)^2
  nlinarith [sq_nonneg ((X n ω-U ω)+(Y n ω-V ω))]

namespace OriginalLSVCoefficientValues

theorem IsUniformGridBracketDensityItoIntegral.integrand_energy_memLp
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {θ F : ℝ→Ω→ℝ} {J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsUniformGridBracketDensityItoIntegral hT μ ℱ W θ F J)
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T)))) :
    MemLp (fun w:Ω×ℝ=>F w.2 w.1) 2 (d.bracketEnergyMeasure μ θ) := by
  letI:=d.bracketEnergyMeasure_finite μ θ hθi
  obtain ⟨C,hC⟩:=hJ.integrand_bounded
  exact (memLp_const C).mono' (hJ.integrand_measurable.comp measurable_swap).aestronglyMeasurable
    (ae_of_all _ (fun w=>hC w.2 w.1))

/-- The genuine difference isometry at the terminal time for two arbitrary
bounded completed integrals. Different approximation grids are reconciled by
the already proved common-refinement identity. -/
theorem IsUniformGridBracketDensityItoIntegral.terminal_difference_isometry
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {θ F G : ℝ→Ω→ℝ}
    {J K : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ F J)
    (hK : d.IsUniformGridBracketDensityItoIntegral hT.le μ ℱ W θ G K)
    (hW : Martingale W ℱ μ)
    (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) :
    (∫ω,(J ⟨d.T,hT.le,le_rfl⟩ ω-K ⟨d.T,hT.le,le_rfl⟩ ω)^2 ∂μ)=
      ∫w,(F w.2 w.1-G w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ := by
  obtain ⟨H,C,hC,hHa,hHb,hHE,hHL⟩:=hJ.approximation
  obtain ⟨I,D,hD,hIa,hIb,hIE,hIL⟩:=hK.approximation
  obtain ⟨CF,hFb⟩:=hJ.integrand_bounded
  obtain ⟨CG,hGb⟩:=hK.integrand_bounded
  let ν:=d.bracketEnergyMeasure μ θ
  letI:IsFiniteMeasure ν:=d.bracketEnergyMeasure_finite μ θ hθi
  let tT:Icc (0:ℝ) d.T:=⟨d.T,hT.le,le_rfl⟩
  let X:=fun n=>elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n+1) tT
  let Y:=fun n=>elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (I n) (n+1) tT
  let Fn:=fun n (w:Ω×ℝ)=>d.uniformStepField n (H n) w.2 w.1
  let Gn:=fun n (w:Ω×ℝ)=>d.uniformStepField n (I n) w.2 w.1
  have hX n : MemLp (X n) 2 μ:=elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
    (fun k _=>((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) (C n) (fun k _=>hHb n k) tT
  have hY n : MemLp (Y n) 2 μ:=elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
    (fun k _=>((hIa n k).mono (ℱ.le _)).aestronglyMeasurable) (D n) (fun k _=>hIb n k) tT
  have hFnm n : Measurable (fun w:ℝ×Ω=>d.uniformStepField n (H n) w.1 w.2):=
    d.uniformStepField_measurable n _ (fun k=>((hHa n k).mono (ℱ.le _)).measurable)
  have hGnm n : Measurable (fun w:ℝ×Ω=>d.uniformStepField n (I n) w.1 w.2):=
    d.uniformStepField_measurable n _ (fun k=>((hIa n k).mono (ℱ.le _)).measurable)
  have hFn n : MemLp (Fn n) 2 ν:=(memLp_const (C n)).mono'
    ((hFnm n).comp measurable_swap).aestronglyMeasurable (ae_of_all _ (fun w=>hHb n _ w.1))
  have hGn n : MemLp (Gn n) 2 ν:=(memLp_const (D n)).mono'
    ((hGnm n).comp measurable_swap).aestronglyMeasurable (ae_of_all _ (fun w=>hIb n _ w.1))
  have hF:=hJ.integrand_energy_memLp hθi
  have hG:=hK.integrand_energy_memLp hθi
  have hFe : Tendsto (fun n=>∫w,(Fn n w-F w.2 w.1)^2 ∂ν) atTop (𝓝 0) := by
    have he n :=d.bracketEnergyMeasure_square_integral μ θ hθm hθi hθn
      (fun s ω=>d.uniformStepField n (H n) s ω-F s ω) ((hFnm n).sub hJ.integrand_measurable)
      (C n+CF) (fun s ω=>(abs_sub _ _).trans (add_le_add (hHb n _ ω) (hFb s ω)))
    simpa only [Fn,ν,he] using hHE
  have hGe : Tendsto (fun n=>∫w,(Gn n w-G w.2 w.1)^2 ∂ν) atTop (𝓝 0) := by
    have he n :=d.bracketEnergyMeasure_square_integral μ θ hθm hθi hθn
      (fun s ω=>d.uniformStepField n (I n) s ω-G s ω) ((hGnm n).sub hK.integrand_measurable)
      (D n+CG) (fun s ω=>(abs_sub _ _).trans (add_le_add (hIb n _ ω) (hGb s ω)))
    simpa only [Gn,ν,he] using hIE
  have hleft:=integral_square_tendsto_of_L2 μ (fun n ω=>X n ω-Y n ω) (fun ω=>J tT ω-K tT ω)
    (fun n=>(hX n).sub (hY n)) ((hJ.integral_memLp tT).sub (hK.integral_memLp tT))
    (L2_square_error_sub_tendsto μ X Y (J tT) (K tT) hX hY (hJ.integral_memLp tT)
      (hK.integral_memLp tT) (hHL tT) (hIL tT))
  have hright:=integral_square_tendsto_of_L2 ν (fun n w=>Fn n w-Gn n w) (fun w=>F w.2 w.1-G w.2 w.1)
    (fun n=>(hFn n).sub (hGn n)) (hF.sub hG)
    (L2_square_error_sub_tendsto ν Fn Gn (fun w=>F w.2 w.1) (fun w=>G w.2 w.1) hFn hGn hF hG hFe hGe)
  have he (n:ℕ) : (∫ω,(X n ω-Y n ω)^2 ∂μ)=∫w,(Fn n w-Gn n w)^2 ∂ν := by
    have hx : X n=elementaryMartingaleIntegral W (d.scalarNormalizationGrid hT.le n) (H n) (n+1) := by
      funext ω
      simp only [X,elementaryMartingaleProcess,elementaryMartingaleSegment,elementaryMartingaleIntegral]
      congr 1; funext k
      rw [min_eq_right (show d.scalarNormalizationGrid hT.le n (k+1)≤tT from (d.scalarNormalizationGrid hT.le n (k+1)).2.2),
        min_eq_right (show d.scalarNormalizationGrid hT.le n k≤tT from (d.scalarNormalizationGrid hT.le n k).2.2)]
    have hy : Y n=elementaryMartingaleIntegral W (d.scalarNormalizationGrid hT.le n) (I n) (n+1) := by
      funext ω
      simp only [Y,elementaryMartingaleProcess,elementaryMartingaleSegment,elementaryMartingaleIntegral]
      congr 1; funext k
      rw [min_eq_right (show d.scalarNormalizationGrid hT.le n (k+1)≤tT from (d.scalarNormalizationGrid hT.le n (k+1)).2.2),
        min_eq_right (show d.scalarNormalizationGrid hT.le n k≤tT from (d.scalarNormalizationGrid hT.le n k).2.2)]
    rw [hx,hy]
    rw [d.uniformStepTerminal_cross_variableBracket_isometry hT μ ℱ W θ hW hQ hW2 hθi.prod_right_ae
      n n (H n) (I n) (hHa n) (hIa n) (C n) (D n) (hC n) (hD n) (hHb n) (hIb n)]
    exact (d.bracketEnergyMeasure_square_integral μ θ hθm hθi hθn
      (fun s ω=>d.uniformStepField n (H n) s ω-d.uniformStepField n (I n) s ω)
      ((hFnm n).sub (hGnm n)) (C n+D n)
      (fun s ω=>(abs_sub _ _).trans (add_le_add (hHb n _ ω) (hIb n _ ω)))).symm
  exact tendsto_nhds_unique (by simpa only [he] using hleft) hright

end OriginalLSVCoefficientValues
end
end LSV
