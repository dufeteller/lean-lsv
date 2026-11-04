import LSV.ActualTimeDependentMoment
import LSV.Classical.ActualMomentEvolution

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The time derivative of an actual weak-law moment is identified a.e.
with its generator integral. No differentiability of the joint density
is assumed. -/
theorem actualLawMoment_derivative_ae (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (hφ : ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)))
    (a b : ℝ) (ha : a∈Ioo 0 g.T) (hb : b∈Ioo 0 g.T) (hab : a<b) :
    ∀ᵐ t : ℝ, t∈Icc a b → HasDerivAt (S.actualLawMoment hg L h)
      (S.actualLawGeneratorMoment hg L
        (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) t) t := by
  let M := S.actualLawMoment hg L h
  let D := S.actualLawGeneratorMoment hg L
    (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z))
  have hi : IntegrableOn D (Icc 0 g.T) volume :=
    S.actualLawGeneratorMoment_integrable hg L _ hφ
  have hDi : IntervalIntegrable D volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hi.mono_set (fun x hx => ⟨ha.1.le.trans hx.1,hx.2.trans hb.2.le⟩))
  have haI : a∈uIcc a b := by rw [uIcc_of_le hab.le]; exact ⟨le_rfl,hab.le⟩
  have hna : ∀ᵐ t : ℝ, t≠a := by simp [ae_iff]
  have hnb : ∀ᵐ t : ℝ, t≠b := by simp [ae_iff]
  filter_upwards [hDi.ae_hasDerivAt_integral,hna,hnb] with t hdt hta htb
  intro ht
  have hti : t∈Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta),lt_of_le_of_ne ht.2 htb⟩
  have htI : t∈uIcc a b := by simpa [uIcc_of_le hab.le] using ht
  have hd := (hdt htI a haI).const_add (M a)
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hti] with x hx
  have hxI : x∈Ioo 0 g.T := ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  have he := S.actualLawMoment_evolution hg L h hφ a ha x hxI hx.1.le
  change M x=M a+(∫ u in a..x, D u)
  linarith

/-- The time-dependent separable test alpha(t)*h(z) is now justified
for the actual constructed probability curve, at all interior pairs.
All source integrability and the moment chain rule are derived. -/
theorem actualLawMoment_time_multiplier (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (hφ : ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)))
    (α : ℝ → ℝ) (hα : ContDiff ℝ 1 α)
    (a b : ℝ) (ha : a∈Ioo 0 g.T) (hb : b∈Ioo 0 g.T) (hab : a<b) :
    α b*S.actualLawMoment hg L h b-α a*S.actualLawMoment hg L h a=
      ∫ t in a..b, deriv α t*S.actualLawMoment hg L h t + α t*
        S.actualLawGeneratorMoment hg L
          (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) t := by
  have hM := S.actualLawMoment_absolutelyContinuous hg L h hφ a b ha hb hab.le
  have hA : AbsolutelyContinuousOnInterval α a b := hα.contDiffOn.absolutelyContinuousOnInterval
  rw [← hA.integral_deriv_mul_eq_sub hM]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [S.actualLawMoment_derivative_ae hg L h hφ a b ha hb hab] with t hdt
  intro ht
  have htI : t∈Icc a b := by
    exact ⟨(uIoc_of_le hab.le ▸ ht).1.le,(uIoc_of_le hab.le ▸ ht).2⟩
  rw [(hdt htI).deriv]

/-- Finite separable space-time tests satisfy the full evolution identity
on the actual curve. This is the approximation class for exp(lambda U). -/
theorem actualLawMoment_finite_time_test (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (N : ℕ)
    (h : Fin N → C(UnitAddTorus (Fin 2),ℝ)) (α : Fin N → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (fun z => h i (normalizedTorusPoint g.initial.Lx g.initial.Ly z)))
    (hα : ∀ i, ContDiff ℝ 1 (α i))
    (a b : ℝ) (ha : a∈Ioo 0 g.T) (hb : b∈Ioo 0 g.T) (hab : a<b) :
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
    have hDi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hD.mono_set (fun x hx => ⟨ha.1.le.trans hx.1,hx.2.trans hb.2.le⟩))
    exact (((hα i).continuous_deriv_one.mul (S.actualLawMoment_continuous hg L (h i))).intervalIntegrable a b).add
      (hDi.continuousOn_mul (hα i).continuous.continuousOn)
  rw [← Finset.sum_sub_distrib]
  simp_rw [S.actualLawMoment_time_multiplier hg L _ (hφ _) _ (hα _) a b ha hb hab]
  exact (intervalIntegral.integral_finsetSum (fun i _ => hi i)).symm

theorem actualLawMoment_derivative_ae_closed (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (hφ : ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z))) :
    ∀ᵐ t : ℝ, t∈Icc 0 g.T → HasDerivAt (S.actualLawMoment hg L h)
      (S.actualLawGeneratorMoment hg L
        (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) t) t := by
  let M := S.actualLawMoment hg L h
  let D := S.actualLawGeneratorMoment hg L
    (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z))
  have hi : IntegrableOn D (Icc 0 g.T) volume :=
    S.actualLawGeneratorMoment_integrable hg L _ hφ
  have hDi := (intervalIntegrable_iff_integrableOn_Icc_of_le g.positive_T.le).mpr hi
  have h0 : (0:ℝ)∈uIcc 0 g.T := by rw [uIcc_of_le g.positive_T.le]; exact ⟨le_rfl,g.positive_T.le⟩
  have hn0 : ∀ᵐ t : ℝ, t≠0 := by simp [ae_iff]
  have hnT : ∀ᵐ t : ℝ, t≠g.T := by simp [ae_iff]
  filter_upwards [hDi.ae_hasDerivAt_integral,hn0,hnT] with t hdt ht0 htT
  intro ht
  have hti : t∈Ioo 0 g.T := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 htT⟩
  have htI : t∈uIcc 0 g.T := by simpa [uIcc_of_le g.positive_T.le] using ht
  apply ((hdt htI 0 h0).const_add (M 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hti] with x hx
  have he := S.actualLawMoment_initial_evolution hg L h hφ x ⟨hx.1.le,hx.2.le⟩
  change M x=M 0+(∫ u in 0..x, D u)
  linarith

/-- Separable time-dependent tests now include the actual initial and
terminal moments. -/
theorem actualLawMoment_time_multiplier_closed (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (hφ : ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)))
    (α : ℝ → ℝ) (hα : ContDiff ℝ 1 α) :
    α g.T*S.actualLawMoment hg L h g.T-α 0*S.actualLawMoment hg L h 0=
      ∫ t in 0..g.T, deriv α t*S.actualLawMoment hg L h t + α t*
        S.actualLawGeneratorMoment hg L
          (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) t := by
  have hM := S.actualLawMoment_absolutelyContinuous_closed hg L h hφ
  have hA : AbsolutelyContinuousOnInterval α 0 g.T := hα.contDiffOn.absolutelyContinuousOnInterval
  rw [← hA.integral_deriv_mul_eq_sub hM]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [S.actualLawMoment_derivative_ae_closed hg L h hφ] with t hdt
  intro ht
  have htI : t∈Icc 0 g.T := by
    exact ⟨(uIoc_of_le g.positive_T.le ▸ ht).1.le,(uIoc_of_le g.positive_T.le ▸ ht).2⟩
  rw [(hdt htI).deriv]

end ClassicalSelectedFiniteDensitySequence
end
end LSV
