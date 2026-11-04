import LSV.ScalarGlobalCurveCompactness
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Domination by a fixed outer-regular measure passes to narrow limits
of probabilities. No densities or moments are assumed. -/
theorem probability_narrow_limit_le_measure
    (μn : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hlim : Tendsto μn atTop (𝓝 μ))
    (ν : Measure ℝ) [ν.OuterRegular] (hb : ∀ n,(μn n : Measure ℝ)≤ν) :
    (μ : Measure ℝ)≤ν := by
  have ho : ∀ U : Set ℝ,IsOpen U→(μ : Measure ℝ) U≤ν U := by
    intro U hU
    exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU).trans
      (liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall (fun n => hb n U))))
  apply Measure.le_iff.mpr
  intro s hs
  rw [Set.measure_eq_iInf_isOpen (μ := ν)]
  apply le_iInf
  intro U
  apply le_iInf
  intro hsU
  apply le_iInf
  intro hU
  exact (measure_mono hsU).trans (ho U hU)

/-- Every time slice dominated by a finite multiple of Lebesgue measure
has a nonnegative measurable density. The conclusion is pointwise in time. -/
theorem probability_density_of_le_volume (μ : ProbabilityMeasure ℝ) (C : ℝ)
    (hb : (μ : Measure ℝ)≤ENNReal.ofReal C • volume) :
    ∃ p : ℝ → ℝ,Measurable p ∧ (∀ x,0≤p x) ∧
      volume.withDensity (fun x => ENNReal.ofReal (p x))=(μ : Measure ℝ) := by
  have hac : (μ : Measure ℝ)≪volume :=
    (Measure.absolutelyContinuous_of_le hb).trans Measure.smul_absolutelyContinuous
  refine ⟨fun x => ((μ : Measure ℝ).rnDeriv volume x).toReal,
    (Measure.measurable_rnDeriv _ _).ennreal_toReal,fun _ => ENNReal.toReal_nonneg,?_⟩
  calc
    volume.withDensity (fun x => ENNReal.ofReal ((μ : Measure ℝ).rnDeriv volume x).toReal)=
        volume.withDensity ((μ : Measure ℝ).rnDeriv volume) := by
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_lt_top (μ : Measure ℝ) volume] with x hx
      exact ENNReal.ofReal_toReal hx.ne
    _=(μ : Measure ℝ) := Measure.withDensity_rnDeriv_eq _ _ hac

/-- The measurable density of a probability is integrable and has mass one;
these conclusions follow from the measure identity, not a separate budget. -/
theorem probability_density_integrable_mass (μ : ProbabilityMeasure ℝ)
    (p : ℝ → ℝ) (hp : Measurable p) (hpos : ∀ x, 0 ≤ p x)
    (he : volume.withDensity (fun x => ENNReal.ofReal (p x)) = (μ : Measure ℝ)) :
    Integrable p ∧ (∫ x, p x) = 1 := by
  have hlin : (∫⁻ x, ENNReal.ofReal (p x)) = 1 := by
    have hh := congrArg (fun ν : Measure ℝ => ν univ) he
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] using hh
  have hi : Integrable p :=
    (lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable (ae_of_all _ hpos)).mp
      (hlin ▸ ENNReal.one_ne_top)
  refine ⟨hi, ?_⟩
  have hh := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)
  rw [hlin] at hh
  have hreal := congrArg ENNReal.toReal hh
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hpos), ENNReal.toReal_one] using hreal

/-- Measure domination gives the corresponding almost-everywhere density
bound. The density on the left is the already chosen representative. -/
theorem probability_density_ae_le (μ : ProbabilityMeasure ℝ)
    (p : ℝ → ℝ) (hp : Measurable p)
    (he : volume.withDensity (fun x => ENNReal.ofReal (p x)) = (μ : Measure ℝ))
    (C : ℝ) (hC : 0 ≤ C) (hb : (μ : Measure ℝ) ≤ ENNReal.ofReal C • volume) :
    ∀ᵐ x ∂volume, p x ≤ C := by
  have hae : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) ≤ ENNReal.ofReal C := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hp.ennreal_ofReal
    intro s hs _
    have hh := hb s
    rw [← he, withDensity_apply _ hs] at hh
    simpa only [Measure.smul_apply, smul_eq_mul, lintegral_const, Measure.restrict_apply_univ] using hh
  exact hae.mono (fun _ hx => (ENNReal.ofReal_le_ofReal_iff hC).mp hx)

end
end LSV
