import LSV.WeightedWeakDerivative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- Changing to the weighted measure requires nonnegativity, not strict
 positivity or a uniform lower bound. -/
theorem integral_weighted_measure (c f : Ω → ℝ)
    (hc : AEMeasurable c μ) (hc0 : ∀ᵐ x ∂μ, 0 ≤ c x) :
    (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (c x))) =
      ∫ x, c x*f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hc.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hc0] with x hx
  simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- Integrability also transfers across the weighted measure; this avoids
using the convention that a nonintegrable Bochner integral equals zero. -/
theorem integrable_weighted_measure (c f : Ω → ℝ)
    (hc : AEMeasurable c μ) (hc0 : ∀ᵐ x ∂μ, 0 ≤ c x) :
    Integrable f (μ.withDensity (fun x => ENNReal.ofReal (c x))) ↔
      Integrable (fun x => c x*f x) μ := by
  rw [integrable_withDensity_iff_integrable_smul₀' hc.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integrable_congr
  filter_upwards [hc0] with x hx
  simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]

set_option maxHeartbeats 800000 in
/-- Distributional identification of the weighted Fisher energy, including
zero weights. The constructed function G satisfies the weak derivative
identity for every test, and its quotient energy is exactly the dual supremum.
The test space is arbitrary: it can contain every smooth compactly supported
test. No density of tests or already existing weak derivative is a premise. -/
theorem distributional_fisher_identification
    (p c : Ω → ℝ) (test div : T →ₗ[ℝ] (Ω → ℝ))
    (hc : AEMeasurable c μ) (hc0 : ∀ᵐ x ∂μ, 0 ≤ c x)
    (hci : Integrable c μ)
    (hm : ∀ t, MemLp (test t) 2 (μ.withDensity (fun x => ENNReal.ofReal (c x))))
    (hi : ∀ t, Integrable (fun x => p x*div t x) μ)
    (hb : BddAbove (Set.range (fun t : T =>
      -2*(∫ x, p x*div t x ∂μ)-(∫ x, c x*(test t x)^2 ∂μ)))) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ Integrable (fun x => (G x)^2/c x) μ ∧
      (∀ t, (∫ x, G x*test t x ∂μ) = -(∫ x, p x*div t x ∂μ)) ∧
      (∀ x, c x = 0 → G x = 0) ∧
      (∫ x, (G x)^2/c x ∂μ) = sSup (Set.range (fun t : T =>
        -2*(∫ x, p x*div t x ∂μ)-(∫ x, c x*(test t x)^2 ∂μ))) := by
  let ν := μ.withDensity (fun x => ENNReal.ofReal (c x))
  have hm' (t : T) : MemLp (fun x => Real.sqrt (1 : ℝ)*test t x) 2 ν := by
    simpa only [Real.sqrt_one, one_mul] using hm t
  let j := weightedTestMap (μ := ν) (fun _ => 1) test hm'
  let l := weakTestFunctional p div hi
  have hnorm (t : T) : ‖j t‖^2 = ∫ x, c x*(test t x)^2 ∂μ := by
    rw [weightedTestMap_norm_sq (fun _ => 1) test hm' (ae_of_all _ (by norm_num))]
    simp only [one_mul]
    exact integral_weighted_measure c _ hc hc0
  have hQ (t : T) : 2*l t-‖j t‖^2 =
      -2*(∫ x, p x*div t x ∂μ)-(∫ x, c x*(test t x)^2 ∂μ) := by
    rw [hnorm]
    change 2*(-(∫ x, p x*div t x ∂μ)) - _ = _
    ring
  have hr : Set.range (fun t => 2*l t-‖j t‖^2) =
      Set.range (fun t => -2*(∫ x, p x*div t x ∂μ)-(∫ x, c x*(test t x)^2 ∂μ)) := by
    congr 1
    funext t
    exact hQ t
  obtain ⟨g,hg,he⟩ := mapped_weak_dissipation_identification j l (by rwa [hr])
  have hgs : Integrable (fun x => c x*(g x)^2) μ :=
    (integrable_weighted_measure c _ hc hc0).mp (Lp.memLp g).integrable_sq
  have hquot : (fun x => (c x*g x)^2/c x) = (fun x => c x*(g x)^2) := by
    funext x
    by_cases hz : c x = 0
    · simp [hz]
    · field_simp
      <;> ring
  have hconst : MemLp (fun _ : Ω => (1 : ℝ)) 2 ν := by
    apply (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr
    apply (integrable_weighted_measure c _ hc hc0).mpr
    simpa only [one_pow, mul_one] using hci
  have hgi : Integrable (fun x => g x) ν := by
    exact (hconst.integrable_mul (Lp.memLp g)).congr (ae_of_all _ (fun x => by
      change (1 : ℝ)*g x = g x
      ring))
  refine ⟨fun x => c x*g x, (integrable_weighted_measure c _ hc hc0).mp hgi,
    hquot.symm ▸ hgs, fun t => ?_, fun x hx => by simp [hx], ?_⟩
  · have hh := hg t
    rw [L2.inner_def] at hh
    have ha : (∫ x, inner ℝ (g x) ((j t) x) ∂ν) = ∫ x, g x*test t x ∂ν := by
      apply integral_congr_ae
      filter_upwards [(hm' t).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]
      change ((hm' t).toLp _) x * g x = _
      rw [hx]
      simp only [Real.sqrt_one, one_mul]
      ring
    rw [ha, integral_weighted_measure c _ hc hc0] at hh
    have heq : (fun x => c x*g x*test t x) = (fun x => c x*(g x*test t x)) := by
      ext x; ring
    rw [heq]
    exact hh
  · rw [hr] at he
    have heq : (∫ x, (c x*g x)^2/c x ∂μ) = ∫ x, c x*(g x)^2 ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        by_cases hz : c x = 0
        · simp [hz]
        · field_simp; <;> ring)
    rw [heq, ← integral_weighted_measure c _ hc hc0, ← he,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by change (g x)^2 = g x*g x; ring)
end
end LSV
