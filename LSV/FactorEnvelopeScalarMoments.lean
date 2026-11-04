import LSV.FactorEnvelopeTimewise
import LSV.ScalarEnvelopeConditionalBudgets

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- A finite nonnegative joint budget yields the actual scalar marginal
moment and its exact real value; no real-integral default is used as evidence. -/
theorem scalar_marginal_moment_from_finite_budget (p : X × Y → ℝ) (F : Y → ℝ)
    (hpm : Measurable p) (hp0 : ∀ᵐ w ∂μ.prod ν, 0 ≤ p w)
    (hFm : Measurable F) (hF0 : ∀ y, 0 ≤ F y)
    (hb : (∫⁻ w, ENNReal.ofReal (p w)*ENNReal.ofReal (F w.2) ∂μ.prod ν)<⊤) :
    Integrable (fun y => F y*(∫ x, p (x,y) ∂μ)) ν ∧
    (∫ y, F y*(∫ x, p (x,y) ∂μ) ∂ν)=
      (∫⁻ w, ENNReal.ofReal (p w)*ENNReal.ofReal (F w.2) ∂μ.prod ν).toReal := by
  have hm : Measurable (fun w : X × Y => F w.2*p w) := (hFm.comp measurable_snd).mul hpm
  have hn : ∀ᵐ w ∂μ.prod ν, 0 ≤ F w.2*p w := hp0.mono (fun w hw => mul_nonneg (hF0 _) hw)
  have he : (∫⁻ w, ENNReal.ofReal (F w.2*p w) ∂μ.prod ν)=
      ∫⁻ w, ENNReal.ofReal (p w)*ENNReal.ofReal (F w.2) ∂μ.prod ν := by
    apply lintegral_congr_ae
    filter_upwards [hp0] with w hw
    rw [ENNReal.ofReal_mul (hF0 _),mul_comm]
  have hi : Integrable (fun w : X × Y => F w.2*p w) (μ.prod ν) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp (he.trans_lt hb).ne
  have hs : (fun y => ∫ x, F y*p (x,y) ∂μ)=(fun y => F y*(∫ x, p (x,y) ∂μ)) := by
    funext y
    exact integral_const_mul _ _
  have hsi := hi.integral_prod_right
  rw [hs] at hsi
  refine ⟨hsi,?_⟩
  have hreal := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hi hn).trans he)
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] at hreal
  rw [integral_prod_symm _ hi,hs] at hreal
  exact hreal

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- Finite moments of the SAME continuous factor law give real, integrable
moments of the SAME density marginal at almost every time. -/
theorem factorLaw_finite_scalar_moment_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (U : ℝ × ℝ → ℝ) (hU : Measurable U)
    (hU0 : ∀ w, 0 ≤ U w)
    (hb : ∀ᵐ t ∂compactTimeMeasure g.T, (∫⁻ z, ENNReal.ofReal (U (t,circleFactorRepresentative g z))
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle))<⊤) :
    ∀ᵐ t ∂compactTimeMeasure g.T,
      Integrable (fun y => U (t,y)*(∫ x in Icc 0 g.initial.Lx, L.density (t,(x,y))))
        (volume.restrict (Icc 0 g.initial.Ly)) ∧
      (∫ y in Icc 0 g.initial.Ly, U (t,y)*(∫ x in Icc 0 g.initial.Lx, L.density (t,(x,y))))=
        (∫⁻ z, ENNReal.ofReal (U (t,circleFactorRepresentative g z))
          ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle)).toReal := by
  have he := S.factorLaw_physical_envelope_timewise hg L (fun w => ENNReal.ofReal (U w)) hU.ennreal_ofReal
  have hp0 := Measure.ae_ae_of_ae_prod (L.nonnegative.filter_mono (ae_mono S.occupationBase_le))
  filter_upwards [he,hp0,hb] with t ht hpt hbt
  have hh := scalar_marginal_moment_from_finite_budget
    (fun z => L.density (t,z)) (fun y => U (t,y))
    ((Lp.stronglyMeasurable L.density).measurable.comp (measurable_const.prodMk measurable_id)) hpt
    (hU.comp (measurable_const.prodMk measurable_id)) (fun y => hU0 (t,y))
    (ht.symm.trans_lt hbt)
  refine ⟨hh.1,?_⟩
  exact hh.2.trans (congrArg ENNReal.toReal ht.symm)
end SelectedFiniteDensitySequence
end
end LSV
