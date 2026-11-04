import LSV.LocalizedItoEnergy
import LSV.UniformGridItoMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The existing bounded integral has finite time-law energy. -/
theorem IsUniformGridItoIntegral.integrand_timeLaw_memLp
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT μ ℱ W F J) :
    MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 d.T))) := by
  obtain ⟨C,hC⟩:=hJ.integrand_bounded
  exact (memLp_const C).mono' (hJ.integrand_measurable.comp measurable_swap).aestronglyMeasurable
    (ae_of_all _ (fun w=>hC w.2 w.1))

/-- Closure of the already constructed bounded Itô integrals in finite
energy. No pointwise boundedness of F is required. The target is specified
by approximation, not by postulating an SDE or an isometry. -/
structure IsFiniteEnergyItoIntegral (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (F : ℝ → Ω → ℝ)
    (J : Icc (0:ℝ) d.T → Ω → ℝ) : Prop where
  integrand_measurable : Measurable (fun w : ℝ × Ω=>F w.1 w.2)
  integrand_memLp : MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 d.T)))
  integral_memLp : ∀t,MemLp (J t) 2 μ
  approximation : ∃ (Fn : ℕ → ℝ → Ω → ℝ) (Jn : ℕ → Icc (0:ℝ) d.T → Ω → ℝ),
    (∀n,d.IsUniformGridItoIntegral hT μ ℱ W (Fn n) (Jn n)) ∧
    (∀n,StronglyAdapted ℱ (Jn n)) ∧
    Tendsto (fun n=>∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2
      ∂μ.prod (volume.restrict (Ioc 0 d.T))) atTop (𝓝 0) ∧
    ∀t,Tendsto (fun n=>∫ω,(Jn n t ω-J t ω)^2 ∂μ) atTop (𝓝 0)

/-- Bounded integral families whose integrands converge in finite energy
have a genuinely constructed terminal L2 limit. No limiting stochastic
integral or Cauchy estimate is supplied as a premise. -/
theorem boundedItoFamily_exists_terminal_limit
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (Fn : ℕ → ℝ → Ω → ℝ) (Jn : ℕ → Icc (0:ℝ) d.T → Ω → ℝ)
    (hJn : ∀n,d.IsUniformGridItoIntegral hT.le μ ℱ W (Fn n) (Jn n))
    (F : ℝ → Ω → ℝ)
    (hF : MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 d.T))))
    (he : Tendsto (fun n=>∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2
      ∂μ.prod (volume.restrict (Ioc 0 d.T))) atTop (𝓝 0)) :
    ∃Y : Lp ℝ 2 μ,Tendsto
      (fun n=>((hJn n).integral_memLp ⟨d.T,hT.le,le_rfl⟩).toLp (Jn n ⟨d.T,hT.le,le_rfl⟩))
      atTop (𝓝 Y) := by
  let tT : Icc (0:ℝ) d.T:=⟨d.T,hT.le,le_rfl⟩
  let ν:=μ.prod (volume.restrict (Ioc 0 d.T))
  have hfn n:= (hJn n).integrand_timeLaw_memLp
  have hc : ∀ε>0,∃N,∀m≥N,∀n≥N,(∫ω,(Jn m tT ω-Jn n tT ω)^2 ∂μ)<ε := by
    intro ε hε
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp he (ε/5) (by positivity)
    refine ⟨N,?_⟩
    intro m hm n hn
    have hm' := hN m hm
    have hn' := hN n hn
    simp only [Real.dist_eq,sub_zero] at hm' hn'
    have hm' := (le_abs_self _).trans_lt hm'
    have hn' := (le_abs_self _).trans_lt hn'
    have hid := (hJn m).difference_isometry (hT:=hT) (hJn n) hW hQ hW2 tT
    have hfub : (∫w : Ω × ℝ,(Fn m w.2 w.1-Fn n w.2 w.1)^2 ∂ν)=
        ∫ω,(∫s in Ioc 0 d.T,(Fn m s ω-Fn n s ω)^2) ∂μ :=
      integral_prod _ ((hfn m).sub (hfn n)).integrable_sq
    have hb:=integral_square_error_triangle ν
      (fun w : Ω × ℝ=>Fn m w.2 w.1) (fun w=>F w.2 w.1) (fun w=>Fn n w.2 w.1)
      (hfn m) hF (hfn n)
    have hswap : (∫w : Ω × ℝ,(F w.2 w.1-Fn n w.2 w.1)^2 ∂ν)=
        ∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2 ∂ν := by
      congr 1
      funext w
      ring
    rw [hswap,hfub] at hb
    rw [hid]
    change (∫ω,(∫s in Ioc 0 d.T,(Fn m s ω-Fn n s ω)^2) ∂μ)<ε
    change (∫w : Ω × ℝ,(Fn m w.2 w.1-F w.2 w.1)^2 ∂ν)<ε/5 at hm'
    change (∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2 ∂ν)<ε/5 at hn'
    linarith
  obtain ⟨Y,hY,-⟩:=exists_L2_limit_of_square_cauchy μ (fun n=>Jn n tT)
    (fun n=>(hJn n).integral_memLp tT) hc
  exact ⟨Y,hY⟩

/-- The finite-energy extension exists as an adapted martingale, obtained
by completing actual bounded stochastic integrals. Constructing bounded
integrals for arbitrary predictable inputs and stopping-time localization
remain separate obligations. -/
theorem exists_finiteEnergyItoIntegral
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (Fn : ℕ → ℝ → Ω → ℝ) (Jn : ℕ → Icc (0:ℝ) d.T → Ω → ℝ)
    (hJn : ∀n,d.IsUniformGridItoIntegral hT.le μ ℱ W (Fn n) (Jn n))
    (hJa : ∀n,StronglyAdapted ℱ (Jn n))
    (F : ℝ → Ω → ℝ) (hFm : Measurable (fun w : ℝ × Ω=>F w.1 w.2))
    (hF : MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 d.T))))
    (he : Tendsto (fun n=>∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2
      ∂μ.prod (volume.restrict (Ioc 0 d.T))) atTop (𝓝 0)) :
    ∃J : Icc (0:ℝ) d.T → Ω → ℝ,Martingale J ℱ μ ∧
      d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J ∧
      ∀t,Tendsto (fun n=>∫ω,(Jn n t ω-J t ω)^2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨Y,hY⟩:=d.boundedItoFamily_exists_terminal_limit hT μ ℱ W hW hQ hW2 Fn Jn hJn F hF he
  obtain ⟨J,hJM,hJ2,hJl,-⟩:=martingale_limit_of_terminal_L2_limit μ ℱ Jn
    (fun n=>(hJn n).martingale (hT:=hT) (hJa n) hW hW2)
    (fun n=>(hJn n).integral_memLp) ⟨d.T,hT.le,le_rfl⟩ (fun t=>t.2.2) Y hY
  exact ⟨J,hJM,⟨hFm,hF,hJ2,Fn,Jn,hJn,hJa,he,hJl⟩,hJl⟩

/-- Isometry survives finite-energy completion on every deterministic
prefix, with no uniform bound on the limit integrand. -/
theorem IsFiniteEnergyItoIntegral.isometry
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    (∫ω,(J t ω)^2 ∂μ)=∫ω,(∫s in Ioc 0 t.1,(F s ω)^2) ∂μ := by
  obtain ⟨Fn,Jn,hJn,hJa,he,hJl⟩:=hJ.approximation
  have hj:=integral_square_tendsto_of_L2 μ (fun n=>Jn n t) (J t)
    (fun n=>(hJn n).integral_memLp t) (hJ.integral_memLp t) (hJl t)
  simp_rw [(hJn _).isometry (hT:=hT) hW hQ hW2 t] at hj
  exact tendsto_nhds_unique hj (timeLaw_energy_tendsto μ d.T t.1 t.2.2 Fn F
    (fun n=>(hJn n).integrand_timeLaw_memLp) hJ.integrand_memLp he)

end OriginalLSVCoefficientValues
end
end LSV
