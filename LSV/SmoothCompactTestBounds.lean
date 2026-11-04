import LSV.Classical.ActualGeneratorMomentBound

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The support radius and all five derivative bounds needed by the LSV
generator are consequences of smooth compact support of the test. -/
theorem smooth_compact_test_generator_bounds (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ R M : ℝ, 0<R ∧ 0≤M ∧
      (∀ z, R≤|z.1| → φ z=0) ∧ (∀ z, R≤|z.2| → φ z=0) ∧
      LSVGeneratorTestBound φ M := by
  obtain ⟨R,hR,hr⟩ := hc.isBounded.exists_pos_norm_lt
  have hcx : HasCompactSupport (partialX φ) := hc.fderiv_apply ℝ (1,0)
  have hcy : HasCompactSupport (partialY φ) := hc.fderiv_apply ℝ (0,1)
  obtain ⟨A,hA⟩ := (smooth_partialX φ hφ).continuous.bounded_above_of_compact_support hcx
  obtain ⟨B,hB⟩ := (smooth_partialX _ (smooth_partialX φ hφ)).continuous.bounded_above_of_compact_support
    (hcx.fderiv_apply ℝ (1,0))
  obtain ⟨C,hC⟩ := (smooth_partialY _ (smooth_partialX φ hφ)).continuous.bounded_above_of_compact_support
    (hcx.fderiv_apply ℝ (0,1))
  obtain ⟨D,hD⟩ := (smooth_partialY _ (smooth_partialY φ hφ)).continuous.bounded_above_of_compact_support
    (hcy.fderiv_apply ℝ (0,1))
  obtain ⟨E,hE⟩ := (smooth_partialY φ hφ).continuous.bounded_above_of_compact_support hcy
  let M := |A|+|B|+|C|+|D|+|E|
  refine ⟨R,M,hR,by dsimp only [M]; positivity,?_,?_,?_⟩
  · intro z hz
    by_contra hn
    have h := hr z (subset_closure hn)
    have hp : |z.1|≤‖z‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le z
    linarith
  · intro z hz
    by_contra hn
    have h := hr z (subset_closure hn)
    have hp : |z.2|≤‖z‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le z
    linarith
  · intro z
    have ha := (hA z).trans (le_abs_self A)
    have hb := (hB z).trans (le_abs_self B)
    have hc' := (hC z).trans (le_abs_self C)
    have hd := (hD z).trans (le_abs_self D)
    have he := (hE z).trans (le_abs_self E)
    simp only [Real.norm_eq_abs] at ha hb hc' hd he
    dsimp only [M]
    constructor
    · linarith [abs_nonneg B,abs_nonneg C,abs_nonneg D,abs_nonneg E]
    constructor
    · linarith [abs_nonneg A,abs_nonneg C,abs_nonneg D,abs_nonneg E]
    constructor
    · linarith [abs_nonneg A,abs_nonneg B,abs_nonneg D,abs_nonneg E]
    constructor
    · linarith [abs_nonneg A,abs_nonneg B,abs_nonneg C,abs_nonneg E]
    · linarith [abs_nonneg A,abs_nonneg B,abs_nonneg C,abs_nonneg D]

end
end LSV
