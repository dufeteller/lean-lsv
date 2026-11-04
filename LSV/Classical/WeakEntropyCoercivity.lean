import LSV.WeakTorusEntropySlicing
import LSV.Classical.ActualWeakCoercivityEntry

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- The actual inverse-factor moment of the same weak density. -/
def weakInverseFactorMoment (_ : S.DissipationRepresentative L) (t : ℝ) : ℝ :=
  ∫ z,L.density (t,z)/(g.timeEta (t,z.2))^2 ∂rectangleMeasure g.initial.Lx g.initial.Ly

/-- The actual factor part of the represented dissipation. -/
def weakFactorEnergy (t : ℝ) : ℝ :=
  ∫ z,(g.timeEta (t,z.2))^2*(r.Dy (t,z))^2/L.density (t,z)
    ∂rectangleMeasure g.initial.Lx g.initial.Ly

/-- Coercivity of the SAME weak density and its actual derivative. The
factor moment is retained inside the integral; no torus supremum enters.
All weak fibre identities are derived, not supplied as additional assumptions. -/
theorem actual_weak_entropy_exponential_coercivity (hg : g.SmoothFactorTimeProfile) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      Real.exp (S.limitConditionalEntropy L t) ≤ 1/g.initial.Ly+
        Real.sqrt (r.weakInverseFactorMoment t*r.weakFactorEnergy t) := by
  have hm := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  have hE : Integrable (fun w : ℝ × (ℝ × ℝ) =>
      L.density w*Real.log (L.density w/g.q (w.1,w.2.1)))
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) :=
    (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp
      (S.actual_conditional_entropy_L1 L).1
  have hQ : Integrable (fun w : ℝ × (ℝ × ℝ) => L.density w/(g.timeEta (w.1,w.2.2))^2)
      (activeRectMeasure g.T g.initial.Lx g.initial.Ly) := by
    have hh := (S.actual_factor_inverse_density_L1 hg L).1
    change Integrable (fun w => ((g.timeEta (w.1,w.2.2))^2)⁻¹*L.density w) _ at hh
    simpa only [div_eq_mul_inv,mul_comm] using hh
  have hfib := periodic_factor_weak_fibres g.T g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy L.density r.Dy r.wy
  have hmargin := S.active_prescribed_marginal L.index L.strict_index L.density L.strong
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  filter_upwards [r.wy.1.prod_right_ae,r.wy.2.1.prod_right_ae,
    Measure.ae_ae_of_ae_prod hp0,Measure.ae_ae_of_ae_prod hmargin,
    hE.prod_right_ae,hQ.prod_right_ae,r.iy.prod_right_ae,
    Measure.ae_ae_of_ae_prod hfib,ae_restrict_mem measurableSet_Ioc]
    with t hpt hDt hp0t hmt hEt hQt hIt hft ht
  have ht' : t∈Icc 0 g.T := ⟨ht.1.le,ht.2⟩
  exact weak_conditional_entropy_exponential_coercivity
    (fun z => L.density (t,z)) (fun z => r.Dy (t,z))
    (fun z => g.timeEta (t,z.2)) (fun x => g.q (t,x)) g.initial.Ly g.initial.hLy
    hpt hDt hp0t
    ((g.continuous_q.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc)
    (ae_of_all _ (g.positive_q t ht')) hmt (g.mass_q t ht') hEt hft
    (ae_of_all _ (fun z => ((g.coeff t).peta z.2).ne'))
    (ae_of_all _ (fun z => r.zy (t,z))) hQt hIt

/-- The factor energy is dominated by the actual total energy. Both
components are computed from the same dissipation representative. -/
theorem actual_weak_factor_energy_le_total (hg : g.SmoothFactorTimeProfile) :
    ∀ᵐ t ∂activeTimeMeasure g.T,
      0≤r.weakInverseFactorMoment t ∧ 0≤r.weakFactorEnergy t ∧
      r.weakFactorEnergy t≤r.timeEnergy t := by
  have hp0 := (S.actual_density_active_rect_L1 L).2.1
  have hx0 := S.limitCenteredPriceInverseDensity_nonnegative hg L
  filter_upwards [Measure.ae_ae_of_ae_prod hp0,Measure.ae_ae_of_ae_prod hx0,
    r.iy.prod_right_ae,r.energy_integrable.prod_right_ae] with t hp hx hi htot
  refine ⟨integral_nonneg_of_ae (hp.mono (fun z hz => div_nonneg hz (sq_nonneg _))),
    integral_nonneg_of_ae (hp.mono (fun z hz =>
      div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hz)),?_⟩
  apply integral_mono_ae hi htot
  filter_upwards [hx] with z hz
  exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hz)

/-- Threshold coercivity with an externally uniform bound Q on the true
inverse moment. This is the premise used by the BV entry comparison. -/
theorem actual_weak_entropy_threshold_coercivity (hg : g.SmoothFactorTimeProfile)
    (hLy : 1≤g.initial.Ly) :
    ∀ᵐ t ∂activeTimeMeasure g.T,∀ Q : ℝ,
      r.weakInverseFactorMoment t≤Q → Real.log 2≤S.limitConditionalEntropy L t →
        Real.exp (2*S.limitConditionalEntropy L t)≤4*Q*r.timeEnergy t := by
  filter_upwards [r.actual_weak_entropy_exponential_coercivity hg,
    r.actual_weak_factor_energy_le_total hg,r.timeEnergy_nonnegative hg] with t he hparts htot
  intro Q hQ hH
  have hh := weak_entropy_threshold_of_exponential_bound (S.limitConditionalEntropy L t)
    g.initial.Ly (r.weakInverseFactorMoment t) (r.weakFactorEnergy t) (r.timeEnergy t)
    hLy hparts.1 hparts.2.1 hparts.2.2 he hH
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) htot)

end ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
end
end LSV
