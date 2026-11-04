import LSV.ActualRepresentedDualPairing
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualDissipationRepresentative
import LSV.Classical.ActualTemporalDissipationDual
import LSV.RepresentedDualAlgebra

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Internal algebraic pairing lemma. Its two scalar weak identities are
instantiated below from the SAME actual derivatives, also after time multiplication. -/
private theorem represented_integral_of_pairings (hg : g.SmoothFactorTimeProfile)
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Continuous f)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly)
    (hx : (∫ w, f w*(r.Dx w*Ψ.1 w) ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
      -(∫ w, f w*(S.limitCenteredPriceDensity L w*periodicTimeTestDerivative _ _ (1,0) Ψ.1 w)
        ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly))
    (hy : (∫ w, f w*(r.Dy w*Ψ.2 w) ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
      -(∫ w, f w*(L.density w*periodicTimeTestDerivative _ _ (0,1) Ψ.2 w)
        ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)) :
    (∫ w, f w*r.representedDualDensity Ψ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
      ∫ w, f w*(S.limitDualData hg L).density Ψ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly := by
  let d := S.limitDualData hg L
  have hm (u : ℝ × (ℝ × ℝ) → ℝ) (hu : Integrable u (activeRectMeasure g.T g.initial.Lx g.initial.Ly))
      (k : ℝ × (ℝ × ℝ) → ℝ) (hk : Continuous k) :
      Integrable (fun w => f w*(u w*k w)) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) := by
    have hh := periodicTimeTest_product_integrable _ _ _ _ hu (fun w => f w*k w) (hf.mul hk)
    have he : (fun w => f w*(u w*k w))=(fun w => u w*(f w*k w)) := by funext w; ring
    rwa [he]
  have hU := hm r.centeredDx (r.centeredDx_integrable hg) _ Ψ.1.property.1.continuous
  have hV := hm r.Dy r.wy.2.1 _ Ψ.2.property.1.continuous
  have hC := hm d.cx d.icx (fun w => (Ψ.1 w)^2) (Ψ.1.property.1.continuous.pow 2)
  have hH := hm d.cy d.icy (fun w => (Ψ.2 w)^2) (Ψ.2.property.1.continuous.pow 2)
  have hB := hm d.B d.iB _ Ψ.1.property.1.continuous
  have hDx := hm r.Dx r.wx.2.1 _ Ψ.1.property.1.continuous
  have hA := hm d.F d.iF _ (periodicTimeTest_derivative_continuous Ψ.1 (1,0))
  have hD := hm d.p d.ip _ (periodicTimeTest_derivative_continuous Ψ.2 (0,1))
  have hr := weighted_represented_pair_integral f
    (fun w => r.centeredDx w*Ψ.1 w) (d.term Ψ 2) (fun w => r.Dy w*Ψ.2 w) (d.term Ψ 4) hU hC hV hH
  have ha := weighted_fiveDualDensity_integral (d.term Ψ 0) (d.term Ψ 1) (d.term Ψ 2)
    (d.term Ψ 3) (d.term Ψ 4) f hA hB hC hD hH
  have hc := centered_pair_integral f r.Dx d.B (Ψ.1 : ℝ × (ℝ × ℝ) → ℝ) hDx hB
  change (∫ w, f w*r.representedDualDensity Ψ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=_ at hr
  change (∫ w, f w*d.density Ψ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=_ at ha
  change (∫ w, f w*(r.centeredDx w*Ψ.1 w) ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=_ at hc
  rw [hr,ha,hc,hx,hy]
  dsimp only [PeriodicDissipationDualData.term,d,ClassicalSelectedFiniteDensitySequence.limitDualData]
  ring

theorem represented_dual_integral (hg : g.SmoothFactorTimeProfile)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    (∫ w, r.representedDualDensity Ψ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
      S.limitTotalDissipationDual L Ψ := by
  have hh := r.represented_integral_of_pairings hg (fun _ => 1) continuous_const Ψ
    (by simpa only [one_mul] using r.wx.2.2 Ψ.1)
    (by simpa only [one_mul] using r.wy.2.2 Ψ.2)
  simp only [one_mul] at hh
  rw [hh]
  exact fiveDualDensity_integral _ _ _ _ _ ((S.limitDualData hg L).term_integrable Ψ 0)
    ((S.limitDualData hg L).term_integrable Ψ 1) ((S.limitDualData hg L).term_integrable Ψ 2)
    ((S.limitDualData hg L).term_integrable Ψ 3) ((S.limitDualData hg L).term_integrable Ψ 4)

/-- Multiplication of the genuine weak tests by φ(t) proves the weighted
pairing for the SAME derivative fields; no new weighted representative is chosen. -/
theorem represented_weighted_dual_integral (hg : g.SmoothFactorTimeProfile) (φ : scalarCompactTests)
    (Ψ : periodicSpaceTimeTests g.initial.Lx g.initial.Ly × periodicSpaceTimeTests g.initial.Lx g.initial.Ly) :
    (∫ w, φ w.1*r.representedDualDensity Ψ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
      (S.limitDualData hg L).weightedDual φ Ψ :=
  r.represented_integral_of_pairings hg (fun w => φ w.1) (φ.property.1.continuous.comp continuous_fst) Ψ
    (periodic_temporal_weak_pairing_x r.wx φ Ψ.1) (periodic_temporal_weak_pairing_y r.wy φ Ψ.2)

theorem represented_energy_exact (hg : g.SmoothFactorTimeProfile) :
    (∫ w, r.energy w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
      sSup (range (fun Ψ => ∫ w, r.representedDualDensity Ψ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)) := by
  have hby : BddAbove (range (S.limitFactorDissipationDual L)) := by
    obtain ⟨B,_,hb⟩ := S.actual_factor_dissipation_dual_bound hg
    refine ⟨B,?_⟩
    rintro _ ⟨χ,rfl⟩
    exact le_of_tendsto (S.actual_factor_dissipation_dual_tendsto hg L χ)
      (Filter.Eventually.of_forall (fun j => hb (L.index j) χ))
  change (∫ w, (r.Dx w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
      S.limitCenteredPriceInverseDensity L w+(g.timeEta (w.1,w.2.2))^2*(r.Dy w)^2/L.density w
      ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=_
  erw [integral_add r.ix r.iy]
  rw [r.ex,r.ey]
  simp_rw [r.represented_dual_integral hg]
  exact (sSup_independent_dual_sum (S.limitCenteredPriceDual L) (S.limitFactorDissipationDual L)
    (S.actual_limit_centered_price_dual_bddAbove hg L) hby).symm
end ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
end
end LSV
