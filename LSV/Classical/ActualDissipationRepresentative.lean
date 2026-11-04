import LSV.ActualDissipationRepresentative
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualTotalDissipationIdentification
import LSV.PeriodicTemporalWeakPairing

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- A RESULT package. `actual_dissipation_representative_exists` constructs
it from S and L. It is not an additional hypothesis of the entropy theorem. -/
structure DissipationRepresentative (L : S.StrongDensityLimit) where
  Dx : ℝ × (ℝ × ℝ) → ℝ
  Dy : ℝ × (ℝ × ℝ) → ℝ
  wx : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly (S.limitCenteredPriceDensity L) Dx (1,0)
  wy : HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density Dy (0,1)
  ix : Integrable (fun w => (Dx w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
    S.limitCenteredPriceInverseDensity L w) (activeRectMeasure g.T g.initial.Lx g.initial.Ly)
  iy : Integrable (fun w => (g.timeEta (w.1,w.2.2))^2*(Dy w)^2/L.density w)
    (activeRectMeasure g.T g.initial.Lx g.initial.Ly)
  zx : ∀ w, S.limitCenteredPriceDensity L w=0 → Dx w=0
  zy : ∀ w, L.density w=0 → Dy w=0
  ex : (∫ w, (Dx w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
    S.limitCenteredPriceInverseDensity L w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
      sSup (range (S.limitCenteredPriceDual L))
  ey : (∫ w, (g.timeEta (w.1,w.2.2))^2*(Dy w)^2/L.density w
    ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=sSup (range (S.limitFactorDissipationDual L))

theorem actual_dissipation_representative_exists (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Nonempty (S.DissipationRepresentative L) := by
  obtain ⟨Dx,wx,ix,zx,ex⟩ := S.actual_centered_price_dissipation_identification hg L
  obtain ⟨Dy,wy,iy,zy,ey⟩ := S.actual_factor_dissipation_identification hg L
  exact ⟨⟨Dx,Dy,wx,wy,ix,iy,zx,zy,ex,ey⟩⟩

namespace DissipationRepresentative
variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

def centeredDx (w : ℝ × (ℝ × ℝ)) : ℝ :=
  r.Dx w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w

def energy (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (r.centeredDx w)^2/S.limitCenteredPriceInverseDensity L w+
    (g.timeEta (w.1,w.2.2))^2*(r.Dy w)^2/L.density w

def representedDualDensity
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (2*(r.centeredDx w*Ψ.1 w)-S.limitCenteredPriceInverseDensity L w*(Ψ.1 w)^2)+
    (2*(r.Dy w*Ψ.2 w)-S.limitFactorInverseDensity L w*(Ψ.2 w)^2)

theorem centeredDx_integrable (hg : g.SmoothFactorTimeProfile) :
    Integrable r.centeredDx (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
  r.wx.2.1.sub (S.actual_centered_price_fields_L1 hg L).2.2.1

theorem energy_integrable : Integrable r.energy (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
  r.ix.add r.iy

theorem representedDualDensity_integrable (hg : g.SmoothFactorTimeProfile)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    Integrable (r.representedDualDensity Ψ) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) := by
  have h0 := periodicTimeTest_product_integrable _ _ _ _ (r.centeredDx_integrable hg) _ Ψ.1.property.1.continuous
  have h1 := periodicTimeTest_product_integrable _ _ _ _ (S.actual_centered_price_fields_L1 hg L).2.1.1
    (fun w => (Ψ.1 w)^2) (Ψ.1.property.1.continuous.pow 2)
  have h2 := periodicTimeTest_product_integrable _ _ _ _ r.wy.2.1 _ Ψ.2.property.1.continuous
  have h3 := periodicTimeTest_product_integrable _ _ _ _ (S.actual_factor_inverse_density_L1 hg L).1
    (fun w => (Ψ.2 w)^2) (Ψ.2.property.1.continuous.pow 2)
  exact ((h0.const_mul 2).sub h1).add ((h2.const_mul 2).sub h3)

theorem centeredDx_zero_of_inverse_zero (w : ℝ × (ℝ × ℝ))
    (h : S.limitCenteredPriceInverseDensity L w=0) : r.centeredDx w=0 := by
  have ha := ne_of_gt (g.positive_a w.1 w.2.1)
  have hF : S.limitCenteredPriceDensity L w=0 := (div_eq_zero_iff.mp h).resolve_right ha
  simp [centeredDx,hF,r.zx w hF]

/-- Square completion including both degenerate sets. -/
theorem representedDualDensity_le_energy (hg : g.SmoothFactorTimeProfile)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    ∀ᵐ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly, r.representedDualDensity Ψ w≤r.energy w := by
  have hx := S.limitCenteredPriceInverseDensity_nonnegative hg L
  have hy := (S.actual_factor_inverse_density_L1 hg L).2.1
  filter_upwards [hx,hy] with w hcx hcy
  have bx : 2*(r.centeredDx w*Ψ.1 w)-S.limitCenteredPriceInverseDensity L w*(Ψ.1 w)^2≤
      (r.centeredDx w)^2/S.limitCenteredPriceInverseDensity L w := by
    by_cases hz : S.limitCenteredPriceInverseDensity L w=0
    · simp [hz,r.centeredDx_zero_of_inverse_zero w hz]
    · have hh := fisher_dual_pointwise (S.limitCenteredPriceInverseDensity L w) (r.centeredDx w) (Ψ.1 w)
        (lt_of_le_of_ne hcx (Ne.symm hz))
      simpa only [mul_assoc] using hh
  have hcform : S.limitFactorInverseDensity L w=L.density w/(g.timeEta (w.1,w.2.2))^2 := by
    dsimp [limitFactorInverseDensity,ClassicalPeriodicScalarCurve.timeFactorInverseWeight]
    rw [div_eq_mul_inv,mul_comm]
  have byy : 2*(r.Dy w*Ψ.2 w)-S.limitFactorInverseDensity L w*(Ψ.2 w)^2≤
      (g.timeEta (w.1,w.2.2))^2*(r.Dy w)^2/L.density w := by
    by_cases hz : S.limitFactorInverseDensity L w=0
    · have hp : L.density w=0 := (div_eq_zero_iff.mp (hcform ▸ hz)).resolve_right
        (pow_ne_zero _ (ne_of_gt ((g.coeff w.1).peta w.2.2)))
      simp [hz,hp,r.zy w hp]
    · have hh := fisher_dual_pointwise (S.limitFactorInverseDensity L w) (r.Dy w) (Ψ.2 w)
        (lt_of_le_of_ne hcy (Ne.symm hz))
      rw [hcform,div_div_eq_mul_div,mul_comm ((r.Dy w)^2)] at hh
      simpa only [hcform,mul_assoc] using hh
  exact add_le_add bx byy
end DissipationRepresentative
end ClassicalSelectedFiniteDensitySequence
end
end LSV
