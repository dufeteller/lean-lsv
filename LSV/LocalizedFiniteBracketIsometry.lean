import LSV.LocalizedVariableBracketFiniteEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A bounded integral is a finite-energy integral by its constant sequence
of bounded approximants. -/
theorem IsUniformGridBracketDensityItoIntegral.toFinite
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {θ F : ℝ→Ω→ℝ} {J : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsUniformGridBracketDensityItoIntegral hT μ ℱ W θ F J)
    (hJa : StronglyAdapted ℱ J)
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T)))) :
    d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ F J := by
  refine ⟨hJ.integrand_measurable,hJ.integrand_energy_memLp hθi,hJ.integral_memLp,
    (fun _=>F),(fun _=>J),(fun _=>hJ),(fun _=>hJa),?_,?_⟩
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))
  · intro t
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))

/-- The terminal difference isometry extends to unbounded finite-energy
integrands by their actual bounded-integral approximations. -/
theorem IsFiniteBracketEnergyItoIntegral.terminal_difference_isometry
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {θ F G : ℝ→Ω→ℝ}
    {J K : Icc (0:ℝ) d.T→Ω→ℝ}
    (hJ : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ F J)
    (hK : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ G K)
    (hW : Martingale W ℱ μ)
    (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθi : Integrable (fun w:Ω×ℝ=>θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hQ : Martingale (fun t ω=>(W t ω)^2-d.bracketDensityPrimitive θ t ω) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) :
    (∫ω,(J ⟨d.T,hT.le,le_rfl⟩ ω-K ⟨d.T,hT.le,le_rfl⟩ ω)^2 ∂μ)=
      ∫w,(F w.2 w.1-G w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ := by
  obtain ⟨Fn,Jn,hJn,-,hFE,hJL⟩:=hJ.approximation
  obtain ⟨Gn,Kn,hKn,-,hGE,hKL⟩:=hK.approximation
  let tT:Icc (0:ℝ) d.T:=⟨d.T,hT.le,le_rfl⟩
  let ν:=d.bracketEnergyMeasure μ θ
  have hleft:=integral_square_tendsto_of_L2 μ
    (fun n ω=>Jn n tT ω-Kn n tT ω) (fun ω=>J tT ω-K tT ω)
    (fun n=>((hJn n).integral_memLp tT).sub ((hKn n).integral_memLp tT))
    ((hJ.integral_memLp tT).sub (hK.integral_memLp tT))
    (L2_square_error_sub_tendsto μ (fun n=>Jn n tT) (fun n=>Kn n tT) (J tT) (K tT)
      (fun n=>(hJn n).integral_memLp tT) (fun n=>(hKn n).integral_memLp tT)
      (hJ.integral_memLp tT) (hK.integral_memLp tT) (hJL tT) (hKL tT))
  have hFn n:=(hJn n).integrand_energy_memLp hθi
  have hGn n:=(hKn n).integrand_energy_memLp hθi
  have hright:=integral_square_tendsto_of_L2 ν
    (fun n (w:Ω×ℝ)=>Fn n w.2 w.1-Gn n w.2 w.1)
    (fun w:Ω×ℝ=>F w.2 w.1-G w.2 w.1)
    (fun n=>(hFn n).sub (hGn n)) (hJ.integrand_memLp.sub hK.integrand_memLp)
    (L2_square_error_sub_tendsto ν (fun n (w:Ω×ℝ)=>Fn n w.2 w.1)
      (fun n (w:Ω×ℝ)=>Gn n w.2 w.1) (fun w:Ω×ℝ=>F w.2 w.1)
      (fun w:Ω×ℝ=>G w.2 w.1) hFn hGn hJ.integrand_memLp hK.integrand_memLp hFE hGE)
  have he n :=(hJn n).terminal_difference_isometry (hT:=hT) (hKn n)
    hW hθm hθi hθn hQ hW2
  exact tendsto_nhds_unique (by simpa only [tT,he] using hleft) hright

end OriginalLSVCoefficientValues
end
end LSV
