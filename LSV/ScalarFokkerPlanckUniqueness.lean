import LSV.ScalarResolventUniquenessL2
import LSV.ScalarCurveOccupationL2
import LSV.ScalarOccupationDensitySlices

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Uniqueness of continuous probability solutions of the scalar
Fokker--Planck equation for bounded uniformly elliptic Borel variance.
Occupation densities, their L2 bounds and the resolvent energy identity
are derived from the weak equations. No density, moment, score bound,
or temporal energy identity is assumed. -/
theorem scalar_fokkerPlanck_probability_curve_unique
    (q ν : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (hν : Continuous ν)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (T amin amax : ℝ)
    (hT : 0<T) (hmin : 0<amin)
    (hb : ∀ t∈Icc 0 T,∀ x,amin≤a (t,x) ∧ a (t,x)≤amax)
    (heq : ∀ f : ℝ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → ∀ t∈Icc 0 T,
      (∫ x,f x ∂(q t:Measure ℝ))=(∫ x,f x ∂(q 0:Measure ℝ))+
        ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s:Measure ℝ))
    (heν : ∀ f : ℝ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → ∀ t∈Icc 0 T,
      (∫ x,f x ∂(ν t:Measure ℝ))=(∫ x,f x ∂(ν 0:Measure ℝ))+
        ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(ν s:Measure ℝ))
    (hzero : q 0=ν 0) : ∀ t∈Icc 0 T,q t=ν t := by
  obtain ⟨p,hp,hp0,_,hp2,hpd,_⟩ :=
    scalar_curve_occupation_exists_L2_density q hq a ha T amin amax hT hmin hb heq
  obtain ⟨r,hr,hr0,_,hr2,hrd,_⟩ :=
    scalar_curve_occupation_exists_L2_density ν hν a ha T amin amax hT hmin hb heν
  have hps := scalarCurveOccupation_l2_density_slices T q hq p hp hp2 (ae_of_all _ hp0) hpd
  have hrs := scalarCurveOccupation_l2_density_slices T ν hν r hr hr2 (ae_of_all _ hr0) hrd
  have hA : 0≤amax := hmin.le.trans ((hb 0 ⟨le_rfl,hT.le⟩ 0).1.trans (hb 0 ⟨le_rfl,hT.le⟩ 0).2)
  have hab (t : ℝ) (ht : t∈Icc 0 T) (x : ℝ) : |a (t,x)|≤amax := by
    rw [abs_of_nonneg (hmin.le.trans (hb t ht x).1)]
    exact (hb t ht x).2
  have hqe := scalar_resolvent_temporal_tests q hq a ha T amax hT.le hA hab heq
  have hνe := scalar_resolvent_temporal_tests ν hν a ha T amax hT.le hA hab heν
  exact scalar_resolvent_temporal_tests_unique_L2 q ν hq hν a p r T amin amax hT.le hmin.le
    ha hp hr hp0 hr0 hb
    (hps.mono (fun _ h=>⟨h.2.1,h.2.2.2.1⟩)) (hrs.mono (fun _ h=>⟨h.2.1,h.2.2.2.1⟩))
    (hps.mono (fun _ h=>h.2.2.2.2.symm)) (hrs.mono (fun _ h=>h.2.2.2.2.symm))
    hp2 hr2 hqe hνe hzero

end
end LSV
