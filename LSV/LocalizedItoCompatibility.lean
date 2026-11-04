import LSV.LocalizedItoZeroEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Equality of the actual integrands before a stopping time implies
indistinguishability of their constructed continuous integrals before that
stopping time. The stopping identity is a conclusion of the energy argument. -/
theorem IsFiniteEnergyItoIntegral.eq_before_stop
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T→Ω→ℝ} {F G : ℝ→Ω→ℝ}
    {J K : Ω→C(Icc (0:ℝ) d.T,ℝ)}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F (fun t ω=>J ω t))
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W G (fun t ω=>K ω t))
    (hJm : Measurable J) (hKm : Measurable K)
    (hJa : StronglyAdapted ℱ (fun t ω=>J ω t)) (hKa : StronglyAdapted ℱ (fun t ω=>K ω t))
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ)
    (τ : Ω→Icc (0:ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω=>(τ ω:WithTop (Icc (0:ℝ) d.T))))
    (he : ∀ᵐω∂μ,∀ᵐs∂volume.restrict (Ioc 0 (τ ω).1),F s ω=G s ω) :
    ∀ᵐω∂μ,∀t≤τ ω,J ω t=K ω t := by
  have hd : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun s ω=>F s ω-G s ω)
      (fun t ω=>(J ω-K ω) t):=hJ.sub (hT:=hT.le) hK hW2
  have hz:=hd.eq_zero_before_stop_of_energy_zero (hT:=hT) (hJm.sub hKm)
    (hJa.sub hKa) hW hQ hW2 τ hτ (he.mono (fun ω hω=>by
      calc
        (∫s in Ioc 0 (τ ω).1,(F s ω-G s ω)^2)=(∫s in Ioc 0 (τ ω).1,(0:ℝ)) :=
          integral_congr_ae (hω.mono (fun s hs=>by dsimp; simp only [hs,sub_self,zero_pow (by norm_num : (2:ℕ)≠0)]))
        _=0:=integral_zero _ _))
  exact hz.mono (fun ω hω t ht=>sub_eq_zero.mp (hω t ht))

/-- The stopped versions of one progressive field agree exactly before the
earlier stop. This is pathwise and needs no regularity in time. -/
theorem stoppedIntegrands_agree_before
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (U : Icc (0:ℝ) d.T→Ω→ℝ)
    (τ σ : Ω→Icc (0:ℝ) d.T) (hle : ∀ω,τ ω≤σ ω)
    (ω : Ω) (s : ℝ) (hs : s∈Ioc 0 (τ ω).1) :
    d.progressiveRealExtension hT (stoppedIntegrand U τ) s ω=
      d.progressiveRealExtension hT (stoppedIntegrand U σ) s ω := by
  have hv : (scalarTimeClamp d.T hT s).1=s:=scalarTimeClamp_value d.T hT s
    ⟨hs.1.le,hs.2.trans (τ ω).2.2⟩
  have ht : scalarTimeClamp d.T hT s≤τ ω:=by change (scalarTimeClamp d.T hT s).1≤_; rw [hv]; exact hs.2
  simp only [progressiveRealExtension,stoppedIntegrand,ite_eq_left ht,ite_eq_left (ht.trans (hle ω))]

end OriginalLSVCoefficientValues
end
end LSV
