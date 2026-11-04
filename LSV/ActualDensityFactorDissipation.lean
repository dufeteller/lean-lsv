import LSV.ActualFactorDissipationIdentification

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- One actual limit density, its two genuine space-time weak spatial
 derivatives, and the completely identified factor dissipation. No weak
 derivative or dual bound is a premise. Centered price identification is NOT
 asserted by this theorem. -/
theorem actual_density_derivatives_and_factor_dissipation
    (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∃ Dx Dy : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density Dx (1,0) ∧
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density Dy (0,1) ∧
      Integrable (fun w => (Dx w)^2/L.density w) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∀ w, L.density w=0 → Dx w=0 ∧ Dy w=0) ∧
      Integrable (fun w => (g.timeEta (w.1,w.2.2))^2*(Dy w)^2/L.density w)
        (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∫ w, (g.timeEta (w.1,w.2.2))^2*(Dy w)^2/L.density w
        ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
          sSup (range (S.limitFactorDissipationDual L)) := by
  obtain ⟨Dx,hx,hxi,hxz,_,_⟩ := S.actual_density_spatial_weak_derivative L 0
  obtain ⟨Dy,hy,hyi,hyz,he⟩ := S.actual_factor_dissipation_identification hg L
  refine ⟨Dx,Dy,?_,hy,hxi,?_,hyi,he⟩
  · simpa only [coordinateVector,ite_true] using hx
  · intro w hw
    exact ⟨hxz w hw,hyz w hw⟩
end SelectedFiniteDensitySequence
end
end LSV
