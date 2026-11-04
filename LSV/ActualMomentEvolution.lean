import LSV.ContinuousWeakMomentEvolution
import LSV.ActualFactorLawWeakEquation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def actualLawMoment (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (h : C(UnitAddTorus (Fin 2),ℝ)) (t : ℝ) : ℝ :=
  ∫ z, h z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))

def actualLawGeneratorMoment (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z, S.torusGenerator L φ (t,z) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))

theorem actualLawMoment_continuous (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (h : C(UnitAddTorus (Fin 2),ℝ)) : Continuous (S.actualLawMoment hg L h) :=
  (ProbabilityMeasure.continuous_integral_continuousMap h).comp (S.torusLawReal_continuous hg L)

theorem actualLawGeneratorMoment_integrable (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Integrable (S.actualLawGeneratorMoment hg L φ) (compactTimeMeasure g.T) := by
  have hh := S.torusGenerator_weighted_law_integrable hg L (fun _ => 1) continuous_const φ hφ
  simp only [one_mul] at hh
  have hi := hh.integral_compProd
  exact hi

/-- Scalar distribution identity for the moment of an actual constructed
law. The temporal test is arbitrary smooth compactly supported in (0,T). -/
theorem actualLawMoment_distribution (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (hφ : ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)))
    (α : scalarCompactTests) (hs : tsupport (α : ℝ → ℝ)⊆Ioo 0 g.T) :
    -(∫ t, S.actualLawMoment hg L h t*deriv (α : ℝ → ℝ) t)=
      ∫ t, S.actualLawGeneratorMoment hg L
        (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) t*α t := by
  let φ := fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)
  have hp := normalized_torus_test_periodic g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy h
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    α.property.2 α.property.1 (by simp)
  have hterminal : α g.T=0 := Function.notMem_support.mp (fun hh =>
    (lt_irrefl g.T) (hs (subset_closure hh)).2)
  have hinitial : α 0=0 := Function.notMem_support.mp (fun hh =>
    (lt_irrefl (0:ℝ)) (hs (subset_closure hh)).1)
  obtain ⟨f,hf,he⟩ := S.actual_torus_iterated_law_weak_equation hg L φ hφ hp
    α (deriv (α : ℝ → ℝ)) K hK
    ((contDiff_infty_iff_deriv.mp α.property.1).2.continuous)
    (fun t => (α.property.1.differentiable (by simp)).differentiableAt.hasDerivAt) hterminal
  have hfh : f=h := by
    apply ContinuousMap.ext
    exact congrFun (torus_function_eq_of_lifts_eq _ _ g.initial.hLx g.initial.hLy f h hf)
  rw [hfh,hinitial,zero_mul,add_zero] at he
  simp_rw [integral_const_mul] at he
  have localize (F A : ℝ → ℝ) (hA : Function.support A⊆Icc 0 g.T) :
      (∫ t, F t*A t ∂compactTimeMeasure g.T)=∫ t, F t*A t := by
    change (∫ t in Icc 0 g.T, F t*A t)=_
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hz : A t=0 := Function.notMem_support.mp (fun hh => ht (hA hh))
    simp [hz]
  have hsα : Function.support (α : ℝ → ℝ)⊆Icc 0 g.T :=
    (subset_tsupport _).trans (hs.trans Ioo_subset_Icc_self)
  have hsd : Function.support (deriv (α : ℝ → ℝ))⊆Icc 0 g.T :=
    support_deriv_subset.trans (hs.trans Ioo_subset_Icc_self)
  change (∫ t, deriv (α : ℝ → ℝ) t*S.actualLawMoment hg L h t ∂compactTimeMeasure g.T)+
    (∫ t, α t*S.actualLawGeneratorMoment hg L φ t ∂compactTimeMeasure g.T)=0 at he
  simp_rw [mul_comm (deriv (α : ℝ → ℝ) _),mul_comm (α _) ] at he
  rw [localize _ _ hsd,localize _ _ hsα] at he
  linarith

/-- Exact evolution of every smooth spatial moment of the SAME torus law,
at all interior pairs of times. Its source integrability is derived from
the genuine four-flux construction, not assumed. -/
theorem actualLawMoment_evolution (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (hφ : ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z))) :
    ∀ s∈Ioo 0 g.T, ∀ t∈Ioo 0 g.T, s≤t →
      S.actualLawMoment hg L h t-S.actualLawMoment hg L h s=
      ∫ x in s..t, S.actualLawGeneratorMoment hg L
        (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) x := by
  apply continuous_weak_moment_evolution _ _ 0 g.T g.positive_T
    (S.actualLawMoment_continuous hg L h)
  · intro u v hu huv hv
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
    have hi : IntegrableOn (S.actualLawGeneratorMoment hg L
        (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z))) (Icc 0 g.T) volume :=
      S.actualLawGeneratorMoment_integrable hg L _ hφ
    exact hi.mono_set
      (fun x hx => ⟨hu.le.trans hx.1,hx.2.trans hv.le⟩)
  · exact S.actualLawMoment_distribution hg L h hφ

/-- Local absolute continuity is a conclusion of the actual weak law,
including for moments whose density has no classical time derivative. -/
theorem actualLawMoment_absolutelyContinuous (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (hφ : ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)))
    (a b : ℝ) (ha : a∈Ioo 0 g.T) (hb : b∈Ioo 0 g.T) (hab : a≤b) :
    AbsolutelyContinuousOnInterval (S.actualLawMoment hg L h) a b := by
  let D := S.actualLawGeneratorMoment hg L
    (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z))
  have hi : IntegrableOn D (Icc 0 g.T) volume :=
    S.actualLawGeneratorMoment_integrable hg L _ hφ
  have hDi : IntervalIntegrable D volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hi.mono_set (fun x hx => ⟨ha.1.le.trans hx.1,hx.2.trans hb.2.le⟩))
  have haI : a∈uIcc a b := by rw [uIcc_of_le hab]; exact ⟨le_rfl,hab⟩
  have hP := hDi.absolutelyContinuousOnInterval_intervalIntegral haI
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => S.actualLawMoment hg L h a) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => S.actualLawMoment hg L h a)).contDiffOn.absolutelyContinuousOnInterval
  apply (hc.add hP).congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hxI : x∈Ioo 0 g.T := ⟨ha.1.trans_le hx.1,hx.2.trans_lt hb.2⟩
  have he := S.actualLawMoment_evolution hg L h hφ a ha x hxI hx.1
  change S.actualLawMoment hg L h a+(∫ z in a..x, D z)=S.actualLawMoment hg L h x
  linarith

theorem actualLawMoment_initial_evolution (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (hφ : ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z))) :
    ∀ t∈Icc 0 g.T, S.actualLawMoment hg L h t-S.actualLawMoment hg L h 0=
      ∫ x in 0..t, S.actualLawGeneratorMoment hg L
        (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) x := by
  have hi : IntegrableOn (S.actualLawGeneratorMoment hg L
      (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z))) (Icc 0 g.T) volume :=
    S.actualLawGeneratorMoment_integrable hg L _ hφ
  exact continuous_moment_evolution_initial_trace _ _ g.T g.positive_T
    (S.actualLawMoment_continuous hg L h)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le g.positive_T.le).mpr hi)
    (S.actualLawMoment_evolution hg L h hφ)

theorem actualLawMoment_absolutelyContinuous_closed (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (h : C(UnitAddTorus (Fin 2),ℝ))
    (hφ : ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z))) :
    AbsolutelyContinuousOnInterval (S.actualLawMoment hg L h) 0 g.T := by
  let D := S.actualLawGeneratorMoment hg L
    (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z))
  have hi : IntegrableOn D (Icc 0 g.T) volume :=
    S.actualLawGeneratorMoment_integrable hg L _ hφ
  have h0 : (0:ℝ)∈uIcc 0 g.T := by rw [uIcc_of_le g.positive_T.le]; exact ⟨le_rfl,g.positive_T.le⟩
  have hDi := (intervalIntegrable_iff_integrableOn_Icc_of_le g.positive_T.le).mpr hi
  have hP := hDi.absolutelyContinuousOnInterval_intervalIntegral h0
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => S.actualLawMoment hg L h 0) 0 g.T :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => S.actualLawMoment hg L h 0)).contDiffOn.absolutelyContinuousOnInterval
  apply (hc.add hP).congr
  intro x hx
  rw [uIcc_of_le g.positive_T.le] at hx
  have he := S.actualLawMoment_initial_evolution hg L h hφ x hx
  change S.actualLawMoment hg L h 0+(∫ z in 0..x, D z)=S.actualLawMoment hg L h x
  linarith

end SelectedFiniteDensitySequence
end
end LSV
