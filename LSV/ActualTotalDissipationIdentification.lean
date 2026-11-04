import LSV.ActualTotalDissipationDual

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

theorem sSup_independent_dual_sum {A B : Type*} [Nonempty A] [Nonempty B]
    (f : A → ℝ) (g : B → ℝ) (hf : BddAbove (range f)) (hg : BddAbove (range g)) :
    sSup (range (fun w : A × B => f w.1+g w.2))=sSup (range f)+sSup (range g) := by
  have hb : BddAbove (range (fun w : A × B => f w.1+g w.2)) := by
    refine ⟨sSup (range f)+sSup (range g),?_⟩
    rintro _ ⟨w,rfl⟩
    exact add_le_add (le_csSup hf (mem_range_self w.1)) (le_csSup hg (mem_range_self w.2))
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨w,rfl⟩
    exact add_le_add (le_csSup hf (mem_range_self w.1)) (le_csSup hg (mem_range_self w.2))
  · have ha (a : A) : f a+sSup (range g)≤sSup (range (fun w : A × B => f w.1+g w.2)) := by
      have hh : sSup (range g)≤sSup (range (fun w : A × B => f w.1+g w.2))-f a := by
        apply csSup_le (range_nonempty _)
        rintro _ ⟨b,rfl⟩
        have he := le_csSup hb (mem_range_self (f:=fun w : A × B => f w.1+g w.2) (a,b))
        linarith
      linarith
    have hh : sSup (range f)≤sSup (range (fun w : A × B => f w.1+g w.2))-sSup (range g) := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨a,rfl⟩
      linarith [ha a]
    linarith

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

theorem actual_limit_total_dual_bddAbove (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    BddAbove (range (S.limitTotalDissipationDual L)) := by
  obtain ⟨B,_,hB⟩ := S.actual_total_dissipation_dual_uniform_bound hg
  refine ⟨B,?_⟩
  rintro _ ⟨Ψ,rfl⟩
  exact le_of_tendsto (S.actual_total_dissipation_dual_tendsto hg L Ψ)
    (Eventually.of_forall (fun j => hB (L.index j) Ψ))

theorem limitFactorDissipationDual_zero (L : S.StrongDensityLimit) :
    S.limitFactorDissipationDual L 0=0 := by
  simp [limitFactorDissipationDual]

theorem actual_limit_centered_price_dual_bddAbove (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    BddAbove (range (S.limitCenteredPriceDual L)) := by
  obtain ⟨B,hB⟩ := S.actual_limit_total_dual_bddAbove hg L
  refine ⟨B,?_⟩
  rintro _ ⟨ψ,rfl⟩
  have hh := hB (mem_range_self (f:=S.limitTotalDissipationDual L) (ψ,0))
  simpa only [limitTotalDissipationDual,S.limitFactorDissipationDual_zero,add_zero] using hh

theorem limitCenteredPriceInverseDensity_nonnegative (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∀ᵐ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly, 0≤S.limitCenteredPriceInverseDensity L w := by
  have hF := (S.limit_flux_integrable_nonnegative hg L.index L.strict_index
    L.density L.strong L.nonnegative L.support).2
  have hm := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have hx : ∀ᵐ w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly, 0≤S.limitCenteredPriceDensity L w :=
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc hm).quasiMeasurePreserving.ae hF
  exact hx.mono (fun w hw => div_nonneg hw (g.positive_a _ _).le)

/-- The ACTUAL centered price dissipation is identified, including its zero
set, with a weak x derivative of the calibrated flux of this SAME p.
Neither a weak derivative nor a bound/convergence for the dual is a premise. -/
theorem actual_centered_price_dissipation_identification (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∃ D : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
        (S.limitCenteredPriceDensity L) D (1,0) ∧
      Integrable (fun w => (D w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
        S.limitCenteredPriceInverseDensity L w) (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∀ w, S.limitCenteredPriceDensity L w=0 → D w=0) ∧
      (∫ w, (D w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
        S.limitCenteredPriceInverseDensity L w ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
          sSup (range (S.limitCenteredPriceDual L)) := by
  have hc := S.actual_centered_price_fields_L1 hg L
  obtain ⟨D,hw,hi,hzero,he⟩ := periodic_centered_weak_derivative_identification
    g.T g.initial.Lx g.initial.Ly (S.limitCenteredPriceDensity L) (S.limitCenteredPriceInverseDensity L)
    (S.limitCenteredPriceShift L) (1,0) hc.1.1 hc.2.1.1
    (S.limitCenteredPriceInverseDensity_nonnegative hg L) hc.2.2.1
    (S.actual_limit_centered_price_dual_bddAbove hg L)
  refine ⟨D,hw,hi,?_,he⟩
  intro w hw0
  have hh := hzero w (by simp [limitCenteredPriceInverseDensity,hw0])
  simpa only [hw0,mul_zero,sub_zero] using hh

/-- Exact assembly of the two components using independent price and factor
fields. The density and its calibrated flux are those of one and the SAME
StrongDensityLimit. This is not a sum of two unrelated existence statements. -/
theorem actual_total_dissipation_identification (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∃ Dx Dy : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
        (S.limitCenteredPriceDensity L) Dx (1,0) ∧
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density Dy (0,1) ∧
      (∀ w, S.limitCenteredPriceDensity L w=0 → Dx w=0) ∧
      (∀ w, L.density w=0 → Dy w=0) ∧
      Integrable (fun w =>
        (Dx w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
          S.limitCenteredPriceInverseDensity L w+
        (g.timeEta (w.1,w.2.2))^2*(Dy w)^2/L.density w)
        (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∫ w, (Dx w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
          S.limitCenteredPriceInverseDensity L w+
        (g.timeEta (w.1,w.2.2))^2*(Dy w)^2/L.density w
        ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)=
          sSup (range (S.limitTotalDissipationDual L)) := by
  obtain ⟨Dx,hwx,hix,hzx,hex⟩ := S.actual_centered_price_dissipation_identification hg L
  obtain ⟨Dy,hwy,hiy,hzy,hey⟩ := S.actual_factor_dissipation_identification hg L
  have hby : BddAbove (range (S.limitFactorDissipationDual L)) := by
    obtain ⟨B,_,hb⟩ := S.actual_factor_dissipation_dual_bound hg
    refine ⟨B,?_⟩
    rintro _ ⟨χ,rfl⟩
    exact le_of_tendsto (S.actual_factor_dissipation_dual_tendsto hg L χ)
      (Eventually.of_forall (fun j => hb (L.index j) χ))
  refine ⟨Dx,Dy,hwx,hwy,hzx,hzy,hix.add hiy,?_⟩
  rw [integral_add hix hiy,hex,hey]
  exact (sSup_independent_dual_sum (S.limitCenteredPriceDual L) (S.limitFactorDissipationDual L)
    (S.actual_limit_centered_price_dual_bddAbove hg L) hby).symm

/-- Variational lower semicontinuity for every convergent selected energy
subsequence. Only scalar convergence is an explicit premise of this GENERIC
lsc statement; no conclusion is built into a new LSV assumption. -/
theorem actual_total_dissipation_lsc_of_energy_tendsto (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (E : ℝ)
    (hE : Tendsto (fun k => ∑ j : Fin (L.index k+1), g.tau (L.index k+1)*
      ((S.trajectory (L.index k)).D j.succ).dissipation) atTop (𝓝 E)) :
    sSup (range (S.limitTotalDissipationDual L))≤E := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨Ψ,rfl⟩
  exact le_of_tendsto_of_tendsto (S.actual_total_dissipation_dual_tendsto hg L Ψ) hE
    (Eventually.of_forall (fun k => S.actual_total_dissipation_dual_integral_bound hg (L.index k) Ψ))

/-- Full lower semicontinuity: no convergence of the scalar energy is an
assumption. The needed coboundedness is derived from the solved entropy budget. -/
theorem actual_total_dissipation_liminf (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    sSup (range (S.limitTotalDissipationDual L))≤
      Filter.liminf (fun k => ∑ j : Fin (L.index k+1), g.tau (L.index k+1)*
        ((S.trajectory (L.index k)).D j.succ).dissipation) atTop := by
  obtain ⟨B,_,hbudget⟩ := S.actual_dissipation_sum_budget hg
  have hbounded : IsBoundedUnder (·≤·) atTop (fun k =>
      ∑ j : Fin (L.index k+1), g.tau (L.index k+1)*
        ((S.trajectory (L.index k)).D j.succ).dissipation) :=
    isBoundedUnder_of ⟨B,fun k => hbudget (L.index k)⟩
  apply csSup_le (range_nonempty _)
  rintro _ ⟨Ψ,rfl⟩
  have ht := S.actual_total_dissipation_dual_tendsto hg L Ψ
  have hh := Filter.liminf_le_liminf
    (Eventually.of_forall (fun k => S.actual_total_dissipation_dual_integral_bound hg (L.index k) Ψ))
    ht.isBoundedUnder_ge hbounded.isCoboundedUnder_flip
  rwa [ht.liminf_eq] at hh

/-- Explicit equality with the conditional quotient of the SAME density. -/
theorem limitCenteredPriceDensity_actual_quotient (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) :
    S.limitCenteredPriceDensity L w =
      g.timeV w*L.density w/g.limitConditionalMoment L.density (w.1,w.2.1) := rfl

/-- Flux formulation of the price energy; this does not assume a pointwise
logarithmic derivative of the limiting conditional law. -/
theorem centered_price_energy_flux_formula (L : S.StrongDensityLimit)
    (D : ℝ × (ℝ × ℝ) → ℝ) (w : ℝ × (ℝ × ℝ)) :
    (D w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
      S.limitCenteredPriceInverseDensity L w =
    g.a (w.1,w.2.1)*(D w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
      S.limitCenteredPriceDensity L w := by
  unfold limitCenteredPriceInverseDensity
  rw [div_div_eq_mul_div,mul_comm]

/-- Complete fixed-torus passage for the SAME actual limit: actual weak
price-flux/factor-density derivatives, their total centered energy, and its
liminf bound. All analytic bounds are derived from the solved approximations. -/
theorem actual_total_dissipation_passage (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∃ Dx Dy : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
        (S.limitCenteredPriceDensity L) Dx (1,0) ∧
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density Dy (0,1) ∧
      (∀ w, S.limitCenteredPriceDensity L w=0 → Dx w=0) ∧
      (∀ w, L.density w=0 → Dy w=0) ∧
      Integrable (fun w =>
        g.a (w.1,w.2.1)*(Dx w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
          S.limitCenteredPriceDensity L w+
        (g.timeEta (w.1,w.2.2))^2*(Dy w)^2/L.density w)
        (activeRectMeasure g.T g.initial.Lx g.initial.Ly) ∧
      (∫ w, g.a (w.1,w.2.1)*(Dx w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
          S.limitCenteredPriceDensity L w+
        (g.timeEta (w.1,w.2.2))^2*(Dy w)^2/L.density w
        ∂activeRectMeasure g.T g.initial.Lx g.initial.Ly)≤
          Filter.liminf (fun k => ∑ j : Fin (L.index k+1), g.tau (L.index k+1)*
            ((S.trajectory (L.index k)).D j.succ).dissipation) atTop := by
  obtain ⟨Dx,Dy,hx,hy,hzx,hzy,hi,he⟩ := S.actual_total_dissipation_identification hg L
  have hform : (fun w =>
      (Dx w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
        S.limitCenteredPriceInverseDensity L w+(g.timeEta (w.1,w.2.2))^2*(Dy w)^2/L.density w)=
      (fun w => g.a (w.1,w.2.1)*(Dx w-S.limitCenteredPriceShift L w*S.limitCenteredPriceDensity L w)^2/
        S.limitCenteredPriceDensity L w+(g.timeEta (w.1,w.2.2))^2*(Dy w)^2/L.density w) := by
    funext w; rw [S.centered_price_energy_flux_formula L Dx]
  refine ⟨Dx,Dy,hx,hy,hzx,hzy,hform ▸ hi,?_⟩
  rw [← hform,he]
  exact S.actual_total_dissipation_liminf hg L
end SelectedFiniteDensitySequence
end
end LSV
