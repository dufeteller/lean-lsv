import LSV.ProbabilityVarianceMoments

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

def normalizedDensityMeasure (p : Ω → ℝ) (q : ℝ) : Measure Ω :=
  ν.withDensity (fun y => ENNReal.ofReal (p y/q))

theorem normalizedDensity_probability (p : Ω → ℝ) (q : ℝ) (hq : 0 < q)
    (hp : Integrable p ν) (hp0 : ∀ᵐ y ∂ν, 0 ≤ p y) (hm : (∫ y, p y ∂ν)=q) :
    IsProbabilityMeasure (normalizedDensityMeasure ν p q) := by
  apply withDensity_probability ν (fun y => p y/q) (hp.div_const q)
    (hp0.mono (fun _ h => div_nonneg h hq.le))
  rw [integral_div,hm,div_self (ne_of_gt hq)]

/-- Integration against the conditional probability is derived from its
actual normalized density, not assumed as a conditional-expectation rule. -/
theorem normalizedDensity_integral (p : Ω → ℝ) (q : ℝ) (hq : 0 < q)
    (hp : Integrable p ν) (hp0 : ∀ᵐ y ∂ν, 0 ≤ p y) (f : Ω → ℝ) :
    (∫ y, f y ∂normalizedDensityMeasure ν p q)=(∫ y, f y*p y ∂ν)/q := by
  have hρ := hp.aestronglyMeasurable.aemeasurable.div_const q
  have hρ0 := hp0.mono (fun _ h => div_nonneg h hq.le)
  have hi := integral_withDensity_ofReal ν (fun y => p y/q) hρ hρ0 f
  refine hi.trans ?_
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by ring)

theorem normalizedDensity_integrable_of_weighted (p : Ω → ℝ) (q : ℝ) (hq : 0 < q)
    (hp : Integrable p ν) (hp0 : ∀ᵐ y ∂ν, 0 ≤ p y) (f : Ω → ℝ)
    (hi : Integrable (fun y => f y*p y) ν) : Integrable f (normalizedDensityMeasure ν p q) := by
  have hρ := hp.aestronglyMeasurable.aemeasurable.div_const q
  apply (integrable_withDensity_iff_integrable_smul₀' hρ.ennreal_ofReal
    (ae_of_all ν (fun y => ENNReal.ofReal_lt_top))).mpr
  apply (hi.div_const q).congr
  filter_upwards [hp0] with y hy
  rw [ENNReal.toReal_ofReal (div_nonneg hy hq.le),smul_eq_mul]
  ring
end
end LSV
