import LSV.LocalizedItoCompletion

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Linearity of the finite-energy completion is inherited from actual
bounded integrals and proved L2 convergence, not placed in its definition. -/
theorem IsFiniteEnergyItoIntegral.sub
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT μ ℱ W G K)
    (hW2 : ∀t,MemLp (W t) 2 μ) :
    d.IsFiniteEnergyItoIntegral hT μ ℱ W (fun s ω=>F s ω-G s ω) (fun t ω=>J t ω-K t ω) := by
  obtain ⟨Fn,Jn,hJn,hJa,hFe,hJe⟩:=hJ.approximation
  obtain ⟨Gn,Kn,hKn,hKa,hGe,hKe⟩:=hK.approximation
  refine ⟨hJ.integrand_measurable.sub hK.integrand_measurable,
    hJ.integrand_memLp.sub hK.integrand_memLp,
    fun t=>(hJ.integral_memLp t).sub (hK.integral_memLp t),
    (fun n s ω=>Fn n s ω-Gn n s ω),(fun n t ω=>Jn n t ω-Kn n t ω),
    (fun n=>(hJn n).sub (hKn n) hW2),(fun n=>(hJa n).sub (hKa n)),?_,?_⟩
  · exact L2_limit_sub (μ.prod (volume.restrict (Ioc 0 d.T))) _ _ _ _
      (fun n=>(hJn n).integrand_timeLaw_memLp) (fun n=>(hKn n).integrand_timeLaw_memLp)
      hJ.integrand_memLp hK.integrand_memLp hFe hGe
  · intro t
    exact L2_limit_sub μ _ _ _ _ (fun n=>(hJn n).integral_memLp t)
      (fun n=>(hKn n).integral_memLp t) (hJ.integral_memLp t) (hK.integral_memLp t)
      (hJe t) (hKe t)

theorem IsFiniteEnergyItoIntegral.difference_isometry
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W G K)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    (∫ω,(J t ω-K t ω)^2 ∂μ)=∫ω,(∫s in Ioc 0 t.1,(F s ω-G s ω)^2) ∂μ :=
  (hJ.sub hK hW2).isometry (hT:=hT) hW hQ hW2 t

/-- Independence of the bounded approximating families. -/
theorem IsFiniteEnergyItoIntegral.unique
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J K : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F K)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) : J t=ᵐ[μ] K t := by
  have hz:=hJ.difference_isometry (hT:=hT) hK hW hQ hW2 t
  simp only [sub_self,zero_pow (by norm_num : (2:ℕ)≠0),integral_zero] at hz
  have hae:=(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun ω=>sq_nonneg _))
    ((hJ.integral_memLp t).sub (hK.integral_memLp t)).integrable_sq).mp hz
  exact hae.mono (fun ω hω=>sub_eq_zero.mp (sq_eq_zero_iff.mp hω))

/-- An adapted representative of the finite-energy integral is a genuine
martingale. Adaptation is derived for the version constructed above. -/
theorem IsFiniteEnergyItoIntegral.martingale
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J) (hJa : StronglyAdapted ℱ J)
    (hW : Martingale W ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ) : Martingale J ℱ μ := by
  obtain ⟨Fn,Jn,hJn,hJna,hFe,hJe⟩:=hJ.approximation
  obtain ⟨I,hIM,he,-,-⟩:=martingale_representative_of_L2_limit μ ℱ Jn
    (fun n=>(hJn n).martingale (hT:=hT) (hJna n) hW hW2)
    (fun n=>(hJn n).integral_memLp) (fun t=>(hJ.integral_memLp t).toLp (J t))
    (fun t=>tendsto_toLp_of_square_error μ (fun n=>Jn n t) (J t)
      (fun n=>(hJn n).integral_memLp t) (hJ.integral_memLp t) (hJe t))
  exact hIM.congr hJa (fun t=>(he t).trans (hJ.integral_memLp t).coeFn_toLp)

/-- Actual bounded truncations are enough: their L2 integrand convergence
is proved, rather than supplied as a further premise. -/
theorem exists_finiteEnergyItoIntegral_of_truncations
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (F : ℝ → Ω → ℝ) (hFm : Measurable (fun w : ℝ × Ω=>F w.1 w.2))
    (hF : MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 d.T))))
    (Jn : ℕ → Icc (0:ℝ) d.T → Ω → ℝ)
    (hJn : ∀n : ℕ,d.IsUniformGridItoIntegral hT.le μ ℱ W
      (fun s ω=>clip (n+1:ℝ) (F s ω)) (Jn n))
    (hJa : ∀n,StronglyAdapted ℱ (Jn n)) :
    ∃J : Icc (0:ℝ) d.T → Ω → ℝ,Martingale J ℱ μ ∧
      d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J := by
  obtain ⟨J,hJM,hJ,-⟩:=d.exists_finiteEnergyItoIntegral hT μ ℱ W hW hQ hW2
    (fun n s ω=>clip (n+1:ℝ) (F s ω)) Jn hJn hJa F hFm hF
    (clip_square_error_tendsto _ _ hF)
  exact ⟨J,hJM,hJ⟩

/-- Completion preserves an almost-surely continuous version, by a proved
uniform subsequence argument. There is no path continuity assumption on
the unknown limit. -/
theorem exists_continuous_finiteEnergyItoIntegral
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ) (hW2 : ∀t,MemLp (W t) 2 μ)
    (Fn : ℕ → ℝ → Ω → ℝ) (Jn : ℕ → Icc (0:ℝ) d.T → Ω → ℝ)
    (hJn : ∀n,d.IsUniformGridItoIntegral hT.le μ ℱ W (Fn n) (Jn n))
    (hJa : ∀n,StronglyAdapted ℱ (Jn n)) (hJc : ∀n ω,Continuous (fun t=>Jn n t ω))
    (F : ℝ → Ω → ℝ) (hFm : Measurable (fun w : ℝ × Ω=>F w.1 w.2))
    (hF : MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 d.T))))
    (he : Tendsto (fun n=>∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2
      ∂μ.prod (volume.restrict (Ioc 0 d.T))) atTop (𝓝 0)) :
    ∃J : Icc (0:ℝ) d.T → Ω → ℝ,Martingale J ℱ μ ∧
      (∀ᵐω ∂μ,Continuous (fun t=>J t ω)) ∧
      d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J := by
  obtain ⟨Y,hY⟩:=d.boundedItoFamily_exists_terminal_limit hT μ ℱ W hW hQ hW2 Fn Jn hJn F hF he
  obtain ⟨J,hJM,hJcont,hJ2,hJl⟩:=continuous_martingale_limit_of_terminal_L2_limit μ ℱ Jn
    (fun n=>(hJn n).martingale (hT:=hT) (hJa n) hW hW2)
    (fun n=>(hJn n).integral_memLp) hJc ⟨d.T,hT.le,le_rfl⟩ (fun t=>t.2.2)
    (d.scalarNormalizationGrid hT.le) (fun n=>n+1) (d.scalarNormalizationGrid_monotone hT)
    (d.scalarNormalizationGrid_end hT) (d.scalarNormalizationGrid_approximates hT) Y hY
  exact ⟨J,hJM,hJcont,⟨hFm,hF,hJ2,Fn,Jn,hJn,hJa,he,hJl⟩⟩


/-- Bounded integrals embed in the finite-energy completion without changing
any stochastic representative. -/
theorem IsUniformGridItoIntegral.toFiniteEnergy
    {d : OriginalLSVCoefficientValues} {hT : 0≤d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsUniformGridItoIntegral hT μ ℱ W F J) (hJa : StronglyAdapted ℱ J) :
    d.IsFiniteEnergyItoIntegral hT μ ℱ W F J := by
  refine ⟨hJ.integrand_measurable,hJ.integrand_timeLaw_memLp,hJ.integral_memLp,
    (fun _=>F),(fun _=>J),(fun _=>hJ),(fun _=>hJa),?_,?_⟩
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))
  · intro t
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))

/-- Equality of continuous finite-energy versions holds outside a single
exceptional set, simultaneously at all times. -/
theorem IsFiniteEnergyItoIntegral.unique_continuous
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J K : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F K)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (hcJ : ∀ᵐω ∂μ,Continuous (fun t=>J t ω))
    (hcK : ∀ᵐω ∂μ,Continuous (fun t=>K t ω)) :
    ∀ᵐω ∂μ,∀t,J t ω=K t ω := by
  obtain ⟨S,hSc,hSd⟩:=TopologicalSpace.exists_countable_dense (Icc (0:ℝ) d.T)
  letI : Countable S:=hSc.to_subtype
  have he : ∀ᵐω ∂μ,∀t : S,J t.1 ω=K t.1 ω :=
    ae_all_iff.mpr (fun t=>hJ.unique (hT:=hT) hK hW hQ hW2 t.1)
  filter_upwards [he,hcJ,hcK] with ω hω hj hk
  have hh : EqOn (fun t=>J t ω) (fun t=>K t ω) S:=fun t ht=>hω ⟨t,ht⟩
  exact fun t=>hh.closure hj hk (hSd t)

/-- The maximal estimate also holds for unbounded finite-energy integrands. -/
theorem IsFiniteEnergyItoIntegral.maximal_energy
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ}
    {J : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F (fun t ω=>J ω t))
    (hJm : Measurable J) (ha : StronglyAdapted ℱ (fun t ω=>J ω t))
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) (t : Icc (0:ℝ) d.T) :
    Integrable (fun ω=>‖scalarStoppedPath t (J ω)‖^2) μ ∧
      (∫ω,‖scalarStoppedPath t (J ω)‖^2 ∂μ)≤4*(∫ω,(∫s in Ioc 0 t.1,(F s ω)^2) ∂μ) := by
  letI : Nonempty (Icc (0:ℝ) d.T):=⟨⟨0,le_rfl,hT.le⟩⟩
  have hM:=hJ.martingale (hT:=hT) ha hW hW2
  have hs:=continuous_martingale_square_maximal μ ℱ
    (fun ω=>scalarStoppedPath t (J ω))
    ((scalarStoppedPath_continuous t).measurable.comp hJm)
    (martingale_deterministic_stop μ ℱ (fun t ω=>J ω t) hM t)
    (fun s=>hJ.integral_memLp (min s t)) ⟨d.T,hT.le,le_rfl⟩
    (d.scalarNormalizationGrid hT.le) (fun n=>n+1)
    (d.scalarNormalizationGrid_monotone hT) (d.scalarNormalizationGrid_end hT)
    (d.scalarNormalizationGrid_approximates hT)
  have ht : min (⟨d.T,hT.le,le_rfl⟩ : Icc (0:ℝ) d.T) t=t:=min_eq_right t.2.2
  simp only [scalarStoppedPath_apply,ht] at hs
  rw [hJ.isometry (hT:=hT) hW hQ hW2 t] at hs
  exact hs

end OriginalLSVCoefficientValues
end
end LSV
