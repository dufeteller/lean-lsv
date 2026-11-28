import LSV.LocalizedGlobalItoIntegral

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Stopped Brownian driver data, deduced from the two original martingale
identities. No stopped driver or bracket identity is an extra premise. -/
theorem unitClock_stopped_driver_data
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t, MemLp (W t) 2 μ) (hc : ∀ω, Continuous (W · ω))
    (τ : Ω → Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T)))) :
    Martingale (fun t ω => W (min t (τ ω)) ω) ℱ μ ∧
    (∀t, MemLp (fun ω => W (min t (τ ω)) ω) 2 μ) ∧
    Integrable (fun w:Ω×ℝ => d.stoppedBracketDensity (fun _ _ => 1) τ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) ∧
    Martingale (fun t ω => (W (min t (τ ω)) ω)^2-
      d.bracketDensityPrimitive (d.stoppedBracketDensity (fun _ _ => 1) τ) t ω) ℱ μ := by
  refine ⟨d.continuous_martingale_stopped hT μ ℱ W hW hc τ hτ, ?_, ?_, ?_⟩
  · intro t
    exact (d.continuous_martingale_stopping_square_le hT μ ℱ W hW hc
      (hW2 ⟨d.T,hT.le,le_rfl⟩) (fun ω => min t (τ ω)) (by
        simpa only [WithTop.coe_min] using (isStoppingTime_const ℱ t).min hτ)).1
  · apply d.stoppedBracketDensity_integrable_of_energy_bound μ (fun _ _=>1) measurable_const
      (ae_of_all _ (fun _=>by norm_num))
      (ae_of_all _ (fun _=>integrableOn_const (by simp [Real.volume_Ioc]))) τ
      (d.finite_stoppingTime_measurable ℱ τ hτ) d.T
    apply ae_of_all
    intro ω
    simpa [bracketDensityPrimitive,(τ ω).2.1] using (τ ω).2.2
  · have hs := d.continuous_martingale_stopped hT μ ℱ _ hQ
      (fun ω => (hc ω).pow 2 |>.sub continuous_subtype_val) τ hτ
    have he (t : Icc (0:ℝ) d.T) (ω : Ω) :
        d.bracketDensityPrimitive (d.stoppedBracketDensity (fun _ _=>1) τ) t ω =
          (min t (τ ω)).1 := by
      rw [d.stoppedBracketDensity_primitive]
      simp [bracketDensityPrimitive,t.2.1,(τ ω).2.1]
    simpa only [he] using hs

/-- Continuous local integrals of the same progressive integrand against
the same unit-clock driver agree on one event at every time, even when their
localizing sequences are different. -/
theorem IsContinuousLocalUnitClockItoIntegral.unique
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W U : Icc (0:ℝ) d.T → Ω → ℝ}
    {I J : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le U) I)
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le U) J)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t, MemLp (W t) 2 μ) (hc : ∀ω, Continuous (W · ω))
    (hU : IsStronglyProgressive ℱ U) :
    ∀ᵐω∂μ, ∀t, I ω t=J ω t := by
  obtain ⟨σ,hσ,_,hσend,hIs⟩ := hI
  obtain ⟨ρ,hρ,_,hρend,hJs⟩ := hJ
  have he (n m : ℕ) : ∀ᵐω∂μ, ∀t, t ≤ min (σ n ω) (ρ m ω) →
      I ω (min t (σ n ω))=J ω (min t (ρ m ω)) := by
    obtain ⟨hWM,hWsq,hθi,hWQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW hQ hW2 hc (σ n) (hσ n)
    obtain ⟨hVM,hVsq,hηi,hVQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW hQ hW2 hc (ρ m) (hρ m)
    have hstop : IsStoppingTime ℱ (fun ω =>
        (min (σ n ω) (ρ m ω) : WithTop (Icc (0:ℝ) d.T))) := by
      simpa only [WithTop.coe_min] using (hσ n).min (hρ m)
    apply d.finiteBracketIntegrals_eq_before_stop hT μ ℱ
      (fun t ω => W (min t (σ n ω)) ω) (fun t ω => W (min t (ρ m ω)) ω)
      (d.stoppedBracketDensity (fun _ _=>1) (σ n))
      (d.stoppedBracketDensity (fun _ _=>1) (ρ m)) hWM hVM
      (d.stoppedBracketDensity_measurable _ measurable_const _ (d.finite_stoppingTime_measurable ℱ _ (hσ n)))
      (d.stoppedBracketDensity_measurable _ measurable_const _ (d.finite_stoppingTime_measurable ℱ _ (hρ m)))
      hθi hηi (ae_of_all _ (fun _ => indicator_nonneg (fun _ _ => by norm_num) _))
      (ae_of_all _ (fun _ => indicator_nonneg (fun _ _ => by norm_num) _))
      hWQ hVQ hWsq hVsq
      (fun ω => (hc ω).comp (continuous_id.min continuous_const))
      (fun ω => (hc ω).comp (continuous_id.min continuous_const)) U
      (fun t ω => I ω (min t (σ n ω))) (fun t ω => J ω (min t (ρ m ω))) hU
      (hIs.integral_property n) (hJs.integral_property m)
      (hIs.integral_martingale n) (hJs.integral_martingale m)
      (fun ω => (I ω).continuous.comp (continuous_id.min continuous_const))
      (fun ω => (J ω).continuous.comp (continuous_id.min continuous_const)) _ hstop
    exact ae_of_all _ (fun ω t ht => by
      rw [min_eq_left (ht.trans (min_le_left _ _)),
        min_eq_left (ht.trans (min_le_right _ _))])
  have hall : ∀ᵐω∂μ, ∀n m, ∀t, t ≤ min (σ n ω) (ρ m ω) →
      I ω (min t (σ n ω))=J ω (min t (ρ m ω)) :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (he n))
  filter_upwards [hall,hσend,hρend] with ω hω hσe hρe
  obtain ⟨n, hn⟩ := hσe
  obtain ⟨m, hm⟩ := hρe
  have hs : σ n ω = ⟨d.T,hT.le,le_rfl⟩ := Subtype.ext (hn n le_rfl)
  have hr : ρ m ω = ⟨d.T,hT.le,le_rfl⟩ := Subtype.ext (hm m le_rfl)
  intro t
  have htσ : t ≤ σ n ω := by rw [hs]; exact t.2.2
  have htρ : t ≤ ρ m ω := by rw [hr]; exact t.2.2
  simpa only [min_eq_left htσ,min_eq_left htρ] using hω n m t (le_min htσ htρ)

/-- A finite integral constructed at an arbitrary stopping time is the
stopped version of the existing local integral. Equality holds at every
time on one full event, without requiring the new stop to belong to the
localizing sequence of that integral. -/
theorem IsContinuousLocalUnitClockItoIntegral.eq_stopped_piece
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W U : Icc (0:ℝ) d.T → Ω → ℝ}
    {I B : Ω → C(Icc (0:ℝ) d.T,ℝ)} {τ : Ω → Icc (0:ℝ) d.T}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le U) I)
    (hB : d.LocalizedBracketIntegralPiece hT.le μ ℱ W
      (d.progressiveRealExtension hT.le U) (fun _ _=>1) τ B)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T))))
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t, MemLp (W t) 2 μ) (hc : ∀ω, Continuous (W · ω))
    (hU : IsStronglyProgressive ℱ U) :
    ∀ᵐω∂μ, ∀t, I ω (min t (τ ω))=B ω t := by
  obtain ⟨σ,hσ,_,hσend,hIs⟩ := hI
  have he (n : ℕ) : ∀ᵐω∂μ, ∀t, t ≤ min (σ n ω) (τ ω) →
      I ω (min t (σ n ω))=B ω t := by
    obtain ⟨hWM,hWsq,hθi,hWQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW hQ hW2 hc (σ n) (hσ n)
    have hstop : IsStoppingTime ℱ (fun ω =>
        (min (σ n ω) (τ ω) : WithTop (Icc (0:ℝ) d.T))) := by
      simpa only [WithTop.coe_min] using (hσ n).min hτ
    apply d.finiteBracketIntegrals_eq_before_stop hT μ ℱ
      (fun t ω => W (min t (σ n ω)) ω) (fun t ω => W (min t (τ ω)) ω)
      (d.stoppedBracketDensity (fun _ _=>1) (σ n))
      (d.stoppedBracketDensity (fun _ _=>1) τ) hWM hB.driver_martingale
      (d.stoppedBracketDensity_measurable _ measurable_const _ (d.finite_stoppingTime_measurable ℱ _ (hσ n)))
      (d.stoppedBracketDensity_measurable _ measurable_const _ (d.finite_stoppingTime_measurable ℱ _ hτ))
      hθi hB.density_integrable
      (ae_of_all _ (fun _ => indicator_nonneg (fun _ _ => by norm_num) _))
      (ae_of_all _ (fun _ => indicator_nonneg (fun _ _ => by norm_num) _))
      hWQ hB.driver_compensator hWsq hB.driver_memLp
      (fun ω => (hc ω).comp (continuous_id.min continuous_const))
      (fun ω => (hc ω).comp (continuous_id.min continuous_const)) U
      (fun t ω => I ω (min t (σ n ω))) (fun t ω => B ω t) hU
      (hIs.integral_property n) hB.integral_property
      (hIs.integral_martingale n) hB.integral_martingale
      (fun ω => (I ω).continuous.comp (continuous_id.min continuous_const))
      (fun ω => (B ω).continuous) _ hstop
    exact ae_of_all _ (fun ω t ht => by
      rw [min_eq_left (ht.trans (min_le_left _ _)),
        min_eq_left (ht.trans (min_le_right _ _))])
  have hall := ae_all_iff.mpr he
  have hpost := hB.constant_after_stop (hT:=hT) hτ
  filter_upwards [hall,hσend,hpost] with ω hω hσe hp
  obtain ⟨n, hn⟩ := hσe
  have hs : σ n ω = ⟨d.T,hT.le,le_rfl⟩ := Subtype.ext (hn n le_rfl)
  intro t
  have ht : min t (τ ω) ≤ σ n ω := by
    rw [hs]
    exact (min t (τ ω)).2.2
  have hh := hω n (min t (τ ω)) (le_min ht (min_le_right _ _))
  rw [min_eq_left ht] at hh
  rw [hh]
  by_cases h : t ≤ τ ω
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h)]
    exact (hp t (le_of_not_ge h)).symm

/-- Construct a bounded-integrand piece on the same stopped conductor.
This also constructs the truncated pieces used in the residual estimate. -/
theorem unitClock_exists_stopped_piece
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration μ ℱ=ℱ)
    (W U : Icc (0:ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t, MemLp (W t) 2 μ) (hc : ∀ω, Continuous (W · ω))
    (hU : IsStronglyProgressive ℱ U) (C : ℝ) (hC : 0≤C)
    (hb : ∀t ω, |U t ω|≤C)
    (τ : Ω → Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T)))) :
    ∃ B : Ω → C(Icc (0:ℝ) d.T,ℝ),
      d.LocalizedBracketIntegralPiece hT.le μ ℱ W
        (d.progressiveRealExtension hT.le U) (fun _ _=>1) τ B := by
  obtain ⟨hWM,hWsq,hθi,hWQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW hQ hW2 hc τ hτ
  have hθm := d.stoppedBracketDensity_measurable (fun _ _=>1) measurable_const τ
    (d.finite_stoppingTime_measurable ℱ τ hτ)
  have hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),
      0≤d.stoppedBracketDensity (fun _ _=>1) τ w.2 w.1 :=
    ae_of_all _ (fun _ => indicator_nonneg (fun _ _=>by norm_num) _)
  obtain ⟨B,hBm,hBM,hBI,hBQ⟩ := d.exists_continuous_progressive_variableBracket_integral
    hT μ ℱ (fun t ω => W (min t (τ ω)) ω) hWM
    (d.stoppedBracketDensity (fun _ _=>1) τ) hθm hθi hθn hWQ hWsq
    (fun ω => (hc ω).comp (continuous_id.min continuous_const)) U hU C hC hb
  rw [hcomplete] at hBM hBI hBQ
  exact ⟨B,hWM,hWsq,hθi,hWQ,hBm,hBM,hBI.toFinite hBM.stronglyAdapted hθi,hBQ⟩

/-- For a bounded integrand, the existing local integral stopped at any
finite stopping time is a genuine finite bracket-energy integral. The bound
is allowed to depend on the particular localized SDE; no uniform bound over
the approximation family is required here. -/
theorem IsContinuousLocalUnitClockItoIntegral.stopped_bounded
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W U : Icc (0:ℝ) d.T → Ω → ℝ}
    {I : Ω → C(Icc (0:ℝ) d.T,ℝ)}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le U) I)
    (hcomplete : relativeCompletedFiltration μ ℱ=ℱ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t, MemLp (W t) 2 μ) (hc : ∀ω, Continuous (W · ω))
    (hU : IsStronglyProgressive ℱ U) (C : ℝ) (hC : 0≤C)
    (hb : ∀t ω, |U t ω|≤C)
    (τ : Ω → Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0:ℝ) d.T)))) :
    d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ
      (fun t ω => W (min t (τ ω)) ω)
      (d.stoppedBracketDensity (fun _ _=>1) τ)
      (d.progressiveRealExtension hT.le U)
      (fun t ω => I ω (min t (τ ω))) := by
  obtain ⟨B,hB⟩ := d.unitClock_exists_stopped_piece hT μ ℱ hcomplete W U
    hW hQ hW2 hc hU C hC hb τ hτ
  have he := hI.eq_stopped_piece (hT:=hT) hB hτ hW hQ hW2 hc hU
  exact hB.integral_property.congr_integral (fun t => he.mono (fun _ h => (h t).symm))

end OriginalLSVCoefficientValues
end
end LSV
