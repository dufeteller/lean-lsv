import LSV.ActualACTimeTest
import LSV.Classical.ActualTimeDependentMoment

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The temporal coefficient needs absolute continuity only on the actual
integration interval. This permits the Riccati profile without imposing
any condition on its formula outside positive time. -/
theorem actualLawMoment_AC_multiplier (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (hφ : ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)))
    (α : ℝ → ℝ) (a b : ℝ) (ha : a∈Icc 0 g.T) (hb : b∈Icc 0 g.T) (hab : a≤b)
    (hα : AbsolutelyContinuousOnInterval α a b) :
    α b*S.actualLawMoment hg L h b-α a*S.actualLawMoment hg L h a=
      ∫ t in a..b, deriv α t*S.actualLawMoment hg L h t + α t*
        S.actualLawGeneratorMoment hg L
          (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) t := by
  have hsub : uIcc a b⊆uIcc 0 g.T := by
    rw [uIcc_of_le hab,uIcc_of_le g.positive_T.le]
    exact fun x hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  have hM := (S.actualLawMoment_absolutelyContinuous_closed hg L h hφ).mono hsub
  rw [← hα.integral_deriv_mul_eq_sub hM]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [S.actualLawMoment_derivative_ae_closed hg L h hφ] with t hdt
  intro ht
  have htI : t∈Icc 0 g.T := by
    have htab := hsub (uIoc_subset_uIcc ht)
    simpa [uIcc_of_le g.positive_T.le] using htab
  rw [(hdt htI).deriv]

theorem actualLawMoment_AC_finite_test (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (N : ℕ)
    (h : Fin N → C(UnitAddTorus (Fin 2),ℝ)) (α : Fin N → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (fun z => h i (normalizedTorusPoint g.initial.Lx g.initial.Ly z)))
    (a b : ℝ) (ha : a∈Icc 0 g.T) (hb : b∈Icc 0 g.T) (hab : a≤b)
    (hα : ∀ i, AbsolutelyContinuousOnInterval (α i) a b) :
    (∑ i, α i b*S.actualLawMoment hg L (h i) b)-
      (∑ i, α i a*S.actualLawMoment hg L (h i) a)=
    ∫ t in a..b, ∑ i, (deriv (α i) t*S.actualLawMoment hg L (h i) t + α i t*
      S.actualLawGeneratorMoment hg L
        (fun z => h i (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) t) := by
  have hi (i : Fin N) : IntervalIntegrable (fun t =>
      deriv (α i) t*S.actualLawMoment hg L (h i) t+α i t*
        S.actualLawGeneratorMoment hg L
          (fun z => h i (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) t) volume a b := by
    have hD : IntegrableOn (S.actualLawGeneratorMoment hg L
        (fun z => h i (normalizedTorusPoint g.initial.Lx g.initial.Ly z))) (Icc 0 g.T) volume :=
      S.actualLawGeneratorMoment_integrable hg L _ (hφ i)
    have hDi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hD.mono_set (fun x hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩))
    exact ((hα i).intervalIntegrable_deriv.mul_continuousOn
      (S.actualLawMoment_continuous hg L (h i)).continuousOn).add
      (hDi.continuousOn_mul (hα i).continuousOn)
  rw [← Finset.sum_sub_distrib]
  simp_rw [S.actualLawMoment_AC_multiplier hg L _ (hφ _) _ a b ha hb hab (hα _)]
  exact (intervalIntegral.integral_finsetSum (fun i _ => hi i)).symm

/-- The actual finite-test identity is instantiated with the Riccati
Taylor coefficients; their temporal regularity is fully discharged. -/
theorem actualLawMoment_Riccati_finite_test (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (N : ℕ)
    (h : Fin N → C(UnitAddTorus (Fin 2),ℝ))
    (hφ : ∀ i, ContDiff ℝ ∞ (fun z => h i (normalizedTorusPoint g.initial.Lx g.initial.Ly z)))
    (C η l₀ a b : ℝ) (hC : 0<C) (hl : 0<l₀)
    (ha : a∈Icc 0 g.T) (hb : b∈Icc 0 g.T) (hab : a≤b) :
    let α := fun i : Fin N => fun t => (factorRiccati C η l₀ t)^i.val/(Nat.factorial i.val : ℝ)
    (∑ i, α i b*S.actualLawMoment hg L (h i) b)-
      (∑ i, α i a*S.actualLawMoment hg L (h i) a)=
    ∫ t in a..b, ∑ i, (deriv (α i) t*S.actualLawMoment hg L (h i) t + α i t*
      S.actualLawGeneratorMoment hg L
        (fun z => h i (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) t) := by
  apply S.actualLawMoment_AC_finite_test hg L N h _ hφ a b ha hb hab
  intro i
  apply (factorRiccati_power_coefficient_AC C η l₀ g.T hC hl g.positive_T.le i.val).mono
  rw [uIcc_of_le hab,uIcc_of_le g.positive_T.le]
  exact fun x hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
end ClassicalSelectedFiniteDensitySequence
end
end LSV
