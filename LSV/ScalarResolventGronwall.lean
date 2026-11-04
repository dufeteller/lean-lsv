import LSV.ScalarResolventDefinite
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Integral Gronwall with zero initial budget. No differentiability of E
is assumed: its continuous primitive is the function to which differential
Gronwall is applied. -/
theorem scalar_zero_of_integral_gronwall
    (E : ℝ → ℝ) (T C : ℝ) (hE : Continuous E)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hi : ∀ t ∈ Icc 0 T, E t ≤ C*(∫ s in 0..t,E s)) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  let F := fun t => ∫ s in 0..t,E s
  have hd (t : ℝ) : HasDerivAt F (E t) t :=
    intervalIntegral.integral_hasDerivAt_right (hE.intervalIntegrable 0 t)
      hE.stronglyMeasurable.stronglyMeasurableAtFilter hE.continuousAt
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hFpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ F t :=
    intervalIntegral.integral_nonneg ht.1 (fun s hs => hn s ⟨hs.1,hs.2.trans ht.2⟩)
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (K := C) hF.continuousOn (fun t (_ : t ∈ Ico 0 T) => (hd t).hasDerivWithinAt)
    (show F 0 = 0 by simp [F]) (by
      intro t ht
      have htc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hn t htc),
        abs_of_nonneg (hFpos t htc)]
      exact hi t htc)
  intro t ht
  have hh := hi t ht
  change E t ≤ C*F t at hh
  rw [hz t ht, mul_zero] at hh
  exact le_antisymm hh (hn t ht)

/-- The final Gronwall step for the separating resolvent energy.
The integrated energy inequality is an EXPLICIT premise here; this lemma
does not derive it from the PDE and must not be advertised as PDE uniqueness
until that premise has been discharged. -/
theorem scalarResolvent_laws_equal_of_integrated_energy_bound
    (μ ν : ℝ → ProbabilityMeasure ℝ) (hμ : Continuous μ) (hν : Continuous ν)
    (T C : ℝ) (hzero : μ 0 = ν 0)
    (henergy : ∀ t ∈ Icc 0 T, scalarResolventEnergy (μ t) (ν t) ≤
      scalarResolventEnergy (μ 0) (ν 0)+
        C*(∫ s in 0..t, scalarResolventEnergy (μ s) (ν s))) :
    ∀ t ∈ Icc 0 T, μ t = ν t := by
  have hc : Continuous (fun t => scalarResolventEnergy (μ t) (ν t)) :=
    scalarResolventEnergy_continuous.comp (hμ.prodMk hν)
  have he := scalar_zero_of_integral_gronwall _ T C hc
    (fun t _ => scalarResolventEnergy_nonneg (μ t) (ν t)) (by
      intro t ht
      have hh := henergy t ht
      simpa only [hzero, scalarResolventEnergy_self, zero_add] using hh)
  intro t ht
  exact (scalarResolventEnergy_eq_zero_iff (μ t) (ν t)).mp (he t ht)

end
end LSV
