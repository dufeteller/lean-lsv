import LSV.LocalizedCompensatorLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The quadratic martingale identity for actual step sums, with the
compensator expressed as a genuine time integral on each path. -/
theorem uniformStepProcess_square_compensated
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (n : ℕ) (H : ℕ → Ω → ℝ)
    (hH : ∀k,StronglyMeasurable[ℱ (d.scalarNormalizationGrid hT.le n k)] (H k))
    (C : ℝ) (hC : 0≤C) (hb : ∀k ω,|H k ω|≤C) :
    Martingale (fun t ω=>(elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n)
      H (n+1) t ω)^2-(∫s in Ioc 0 t.1,(d.uniformStepField n H s ω)^2)) ℱ μ := by
  have h:=elementaryMartingaleProcess_square_compensated μ ℱ W (fun t _=>t.1) hW hQ hW2
    (d.scalarNormalizationGrid hT.le n) (d.scalarNormalizationGrid_monotone hT n) H hH C hC hb (n+1)
  have he (t : Icc (0:ℝ) d.T) (ω : Ω) :
      elementaryIntegralCompensator (fun (t : Icc (0:ℝ) d.T) (_ : Ω)=>t.1)
        (d.scalarNormalizationGrid hT.le n) H (n+1) t ω=
        ∫s in Ioc 0 t.1,(d.uniformStepField n H s ω)^2 := by
    have hmin (u v : Icc (0:ℝ) d.T) : (min u v).1=min u.1 v.1 := by
      by_cases huv : u≤v
      · rw [min_eq_left huv,min_eq_left (show u.1≤v.1 from huv)]
      · have hvu:=le_of_not_ge huv
        rw [min_eq_right hvu,min_eq_right (show v.1≤u.1 from hvu)]
    simpa only [elementaryIntegralCompensator,hmin,min_comm] using
      d.uniformStepField_prefix_energy_identity hT n H C hb ω t
  simpa only [he] using h

/-- A bounded completed integral has an adapted version of its cumulative
energy as a quadratic compensator. The identity is derived from the actual
step sums and convergence of their energies. -/
theorem IsUniformGridItoIntegral.exists_square_compensator
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT.le μ ℱ W F J) (hJa : StronglyAdapted ℱ J)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) :
    ∃A : Icc (0:ℝ) d.T → Ω → ℝ,StronglyAdapted ℱ A ∧ (∀t,Integrable (A t) μ) ∧
      (∀t,A t=ᵐ[μ] (fun ω=>∫s in Ioc 0 t.1,(F s ω)^2)) ∧
      Martingale (fun t ω=>(J t ω)^2-A t ω) ℱ μ := by
  obtain ⟨H,C,hC,hHa,hHb,hHe,hHl⟩:=hJ.approximation
  let Fn:=fun n=>d.uniformStepField n (H n)
  let X:=fun n=>elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n) (H n) (n+1)
  have hFm (n : ℕ) : Measurable (fun w : ℝ × Ω=>Fn n w.1 w.2):=
    d.uniformStepField_measurable n (H n) (fun k=>((hHa n k).mono (ℱ.le _)).measurable)
  have hFn (n : ℕ) : MemLp (fun w : Ω × ℝ=>Fn n w.2 w.1) 2
      (μ.prod (volume.restrict (Ioc 0 d.T))) := by
    exact (memLp_const (C n)).mono' ((hFm n).comp measurable_swap).aestronglyMeasurable
      (ae_of_all _ (fun w=>hHb n _ w.1))
  have hF:=hJ.integrand_timeLaw_memLp
  have he : Tendsto (fun n=>∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2
      ∂μ.prod (volume.restrict (Ioc 0 d.T))) atTop (𝓝 0) := by
    have hid (n : ℕ) : (∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2
        ∂μ.prod (volume.restrict (Ioc 0 d.T)))=
        ∫ω,(∫s in Ioc 0 d.T,(Fn n s ω-F s ω)^2) ∂μ:=
      integral_prod _ ((hFn n).sub hF).integrable_sq
    simpa only [hid] using hHe
  apply exists_square_compensator_of_L2_L1_limit μ ℱ X
    (fun n t ω=>∫s in Ioc 0 t.1,(Fn n s ω)^2)
    (fun n t=>elementaryMartingaleProcess_memLp_two μ W hW2 _ _ (n+1)
      (fun k _=>((hHa n k).mono (ℱ.le _)).aestronglyMeasurable) (C n) (fun k _=>hHb n k) t)
    (fun n t=>(timeLaw_memLp_prefix μ d.T t.1 t.2.2 (Fn n) (hFn n)).integrable_sq.integral_prod_left)
    (fun n=>d.uniformStepProcess_square_compensated hT μ ℱ W hW hQ hW2 n (H n)
      (hHa n) (C n) (hC n) (hHb n))
    J (fun t ω=>∫s in Ioc 0 t.1,(F s ω)^2) hJa hJ.integral_memLp
    (fun t=>(timeLaw_memLp_prefix μ d.T t.1 t.2.2 F hF).integrable_sq.integral_prod_left)
    hHl (fun t=>timeLaw_primitive_square_L1 μ d.T t.1 t.2.2 Fn F hFn hF he)

/-- The quadratic martingale identity survives completion to unbounded
finite-energy integrands. No fourth moments are imposed on the integral,
and no boundedness is imposed on F. -/
theorem IsFiniteEnergyItoIntegral.exists_square_compensator
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J) (hJa : StronglyAdapted ℱ J)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) :
    ∃A : Icc (0:ℝ) d.T → Ω → ℝ,StronglyAdapted ℱ A ∧ (∀t,Integrable (A t) μ) ∧
      (∀t,A t=ᵐ[μ] (fun ω=>∫s in Ioc 0 t.1,(F s ω)^2)) ∧
      Martingale (fun t ω=>(J t ω)^2-A t ω) ℱ μ := by
  obtain ⟨Fn,Jn,hJn,hJaN,hFe,hJe⟩:=hJ.approximation
  choose B hBa hBi hBe hBQ using fun n=>(hJn n).exists_square_compensator (hT:=hT) (hJaN n) hW hQ hW2
  apply exists_square_compensator_of_L2_L1_limit μ ℱ Jn B
    (fun n=>(hJn n).integral_memLp) hBi hBQ J (fun t ω=>∫s in Ioc 0 t.1,(F s ω)^2)
    hJa hJ.integral_memLp
    (fun t=>(timeLaw_memLp_prefix μ d.T t.1 t.2.2 F hJ.integrand_memLp).integrable_sq.integral_prod_left)
    hJe
  intro t
  have hid (n : ℕ) : (∫ω,|B n t ω-(∫s in Ioc 0 t.1,(F s ω)^2)| ∂μ)=
      ∫ω,|(∫s in Ioc 0 t.1,(Fn n s ω)^2)-(∫s in Ioc 0 t.1,(F s ω)^2)| ∂μ := by
    apply integral_congr_ae
    exact (hBe n t).mono (fun _ h=>by dsimp only; rw [h])
  simp only [hid]
  exact timeLaw_primitive_square_L1 μ d.T t.1 t.2.2 Fn F
    (fun n=>(hJn n).integrand_timeLaw_memLp) hJ.integrand_memLp hFe

end OriginalLSVCoefficientValues
end
end LSV
