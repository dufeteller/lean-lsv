import LSV.ActualWeakScalarLimit
import LSV.Classical.ActualWeakFourierLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem actual_scalar_temporal_residual_tendsto (hg : g.SmoothFactorTimeProfile)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hpχ : Function.Periodic χ g.initial.Lx)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hderiv : ∀ t, HasDerivAt β (β' t) t)
    (hterminal : β g.T = 0) :
    Tendsto (fun n => S.temporalWeakResidual n β β' (fun z => χ z.1)) atTop (𝓝 0) := by
  have hφ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => χ z.1) := hχ.comp contDiff_fst
  have hpφ : PeriodicXY (fun z : ℝ × ℝ => χ z.1) g.initial.Lx g.initial.Ly :=
    ⟨fun _ => hpχ,fun _ _ => rfl⟩
  have hq := S.actual_generator_time_quadrature_tendsto hg _ hφ hpφ β K hβ
  have he n : S.temporalWeakResidual n β β' (fun z => χ z.1) =
      (∫ t, β t*S.temporalGenerator n (fun z => χ z.1) t) -
        S.leftGeneratorPairing n β (fun z => χ z.1) := by
    have hh := (S.trajectory n).time_equation_scalar χ hχ.continuous β β' hβ' hderiv
    change (∫ t, β' t * finiteCellStep (g.tau (n+1))
      (fun i => densityTestPairing g.initial.Lx g.initial.Ly ((S.trajectory n).D i.succ).p
        (fun z => χ z.1)) t) +
      S.leftGeneratorPairing n β (fun z => χ z.1) +
      β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p (fun z => χ z.1) -
      β (((n+1:ℕ):ℝ)*g.tau (n+1)) * densityTestPairing g.initial.Lx g.initial.Ly
        ((S.trajectory n).D (Fin.last (n+1))).p (fun z => χ z.1) = 0 at hh
    rw [g.total_grid_time _ (Nat.succ_pos n),hterminal,zero_mul,sub_zero] at hh
    unfold temporalWeakResidual
    linarith
  simpa only [he] using hq

/-- Scalar tests satisfy the SAME limiting nonlinear equation, via exact
marginal closure rather than a missing Galerkin equation. -/
theorem actual_weak_identity_scalar (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hpχ : Function.Periodic χ g.initial.Lx)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hderiv : ∀ t, HasDerivAt β (β' t) t)
    (hterminal : β g.T = 0) :
    (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1 * χ w.1.2 *
      g.limitAssociatedDensity L.density w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    (∫ w, g.limitGeneratorKernel L.density β (fun z => χ z.1) w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p (fun z => χ z.1) = 0 := by
  exact S.actual_weak_identity_of_residual hg L _ (hχ.comp contDiff_fst)
    ⟨fun _ => hpχ,fun _ _ => rfl⟩ β β' hβ.continuous hβ'
    (S.actual_scalar_temporal_residual_tendsto hg χ hχ hpχ β β' K hβ hβ' hderiv hterminal)

/-- The constructed density and its actual conditional fluxes satisfy the
weak equation for ALL real Fourier modes, including zero factor frequency. -/
theorem actual_weak_identity_all_fourier (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (nx ny : ℤ) (sine : Bool)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β)
    (hβ' : Continuous β') (hderiv : ∀ t, HasDerivAt β (β' t) t)
    (hterminal : β g.T = 0) :
    (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1 *
      realFourierMode g.initial.Lx g.initial.Ly nx ny sine (w.1.2,w.2) *
      g.limitAssociatedDensity L.density w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    (∫ w, g.limitGeneratorKernel L.density β
      (realFourierMode g.initial.Lx g.initial.Ly nx ny sine) w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p
      (realFourierMode g.initial.Lx g.initial.Ly nx ny sine) = 0 := by
  by_cases hny : ny=0
  · subst ny
    let χ : ℝ → ℝ := fun x => realFourierMode g.initial.Lx g.initial.Ly nx 0 sine (x,0)
    have hχ : ContDiff ℝ ∞ χ := (realFourierMode_smooth _ _ nx 0 sine).comp
      (contDiff_id.prodMk contDiff_const)
    have hp : Function.Periodic χ g.initial.Lx := by
      cases sine with
      | false => exact (realFourier_cos_periodic _ _ g.initial.hLx g.initial.hLy nx 0).1 0
      | true => exact (realFourier_sin_periodic _ _ g.initial.hLx g.initial.hLy nx 0).1 0
    have he : realFourierMode g.initial.Lx g.initial.Ly nx 0 sine = fun z => χ z.1 :=
      realFourierMode_scalar _ _ nx sine
    rw [he]
    exact S.actual_weak_identity_scalar hg L χ hχ hp β β' K hβ hβ' hderiv hterminal
  · exact S.actual_weak_identity_non_scalar_fourier hg L nx ny hny sine
      β β' K hβ hβ' hderiv hterminal

end ClassicalSelectedFiniteDensitySequence
end
end LSV
