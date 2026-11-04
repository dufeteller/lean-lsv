import LSV.ScalarClassicalTimeEquation

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- The time equation, integrated between the genuine endpoint traces. -/
theorem periodicScalarExtension_evolution (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (n : ℕ) (t x : ℝ) (ht : t∈Icc 0 d.T) :
    d.periodicScalarExtension (f n) (t,x)=d.periodicScalarExtension (f n) (0,x)+
      ∫ s in 0..t, d.recoveredTimeJet f n (s,x) := by
  by_cases ht0 : t=0
  · simp [ht0]
  have hc := (d.periodicScalarExtension_continuous n σ (f n) (hlim n)).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  have hi := (d.recoveredTimeJet_continuous f σ hlim n).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (lt_of_le_of_ne ht.1 (Ne.symm ht0))
    (fun s hs => d.periodicScalarExtension_hasDerivAt_time f σ hσ hlim n s x
      ⟨hs.1,hs.2.trans_le ht.2⟩)
    (hi.intervalIntegrable 0 t)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [Function.comp_def,id_eq] at he
  linarith

/-- At either endpoint the appropriate one-sided derivative is recovered.
The clamped extension is NOT asserted to be differentiable across t=0 or T. -/
theorem periodicScalarExtension_hasDerivWithinAt_time (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (n : ℕ) (t x : ℝ) (ht : t∈Icc 0 d.T) :
    HasDerivWithinAt (fun s => d.periodicScalarExtension (f n) (s,x))
      (d.recoveredTimeJet f n (t,x)) (Icc 0 d.T) t := by
  have hc := (d.recoveredTimeJet_continuous f σ hlim n).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add
      (d.periodicScalarExtension (f n) (0,x))
  exact hd.hasDerivWithinAt.congr
    (fun s hs => d.periodicScalarExtension_evolution f σ hσ hlim n s x hs)
    (d.periodicScalarExtension_evolution f σ hσ hlim n t x ht)

end SmoothPeriodicScalarInput
end
end LSV
