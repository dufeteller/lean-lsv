import LSV.WeakDissipation

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- Embed actual test functions into L² using sqrt(c). The weight may vanish. -/
def weightedTestMap (c : Ω → ℝ) (test : T →ₗ[ℝ] (Ω → ℝ))
    (hm : ∀ t, MemLp (fun x => Real.sqrt (c x)*test t x) 2 μ) :
    T →ₗ[ℝ] Lp ℝ 2 μ where
  toFun t := (hm t).toLp _
  map_add' t u := by
    apply Lp.ext
    filter_upwards [(hm (t+u)).coeFn_toLp, (hm t).coeFn_toLp,
      (hm u).coeFn_toLp, Lp.coeFn_add ((hm t).toLp _) ((hm u).toLp _)] with x ha hb hc hd
    rw [ha, hd]
    simp only [Pi.add_apply]
    rw [hb, hc]
    simp only [map_add, Pi.add_apply]
    ring
  map_smul' r t := by
    apply Lp.ext
    filter_upwards [(hm (r • t)).coeFn_toLp, (hm t).coeFn_toLp,
      Lp.coeFn_smul r ((hm t).toLp _)] with x ha hb hc
    simp only [RingHom.id_apply]
    rw [ha, hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hb]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The distribution is defined by its integral, not by a hypothesized flux. -/
def weakTestFunctional (p : Ω → ℝ) (div : T →ₗ[ℝ] (Ω → ℝ))
    (hi : ∀ t, Integrable (fun x => p x*div t x) μ) : T →ₗ[ℝ] ℝ where
  toFun t := -(∫ x, p x*div t x ∂μ)
  map_add' t u := by
    simp only [map_add, Pi.add_apply, mul_add]
    rw [integral_add (hi t) (hi u)]
    ring
  map_smul' r t := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    have he : (fun x => p x*(r*div t x)) = (fun x => r*(p x*div t x)) := by
      ext x; ring
    rw [he, integral_const_mul]
    simp only [RingHom.id_apply]
    ring

theorem weightedTestMap_norm_sq (c : Ω → ℝ) (test : T →ₗ[ℝ] (Ω → ℝ))
    (hm : ∀ t, MemLp (fun x => Real.sqrt (c x)*test t x) 2 μ)
    (hc : ∀ᵐ x ∂μ, 0 ≤ c x) (t : T) :
    ‖weightedTestMap c test hm t‖^2 = ∫ x, c x*(test t x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hm t).coeFn_toLp, hc] with x hx hcx
  change (weightedTestMap c test hm t) x * (weightedTestMap c test hm t) x = _
  change ((hm t).toLp _) x * ((hm t).toLp _) x = _
  rw [hx]
  nlinarith [Real.sq_sqrt hcx]

/-- A bounded distributional quadratic form constructs a genuine weak
 derivative sqrt(c)*g and identifies its normalized L² energy with the dual
 supremum. Neither a weak derivative nor integration by parts is assumed.
The test derivative div is supplied by the chosen smooth test space. -/
theorem weighted_weak_derivative_identification
    (p c : Ω → ℝ) (test div : T →ₗ[ℝ] (Ω → ℝ))
    (hm : ∀ t, MemLp (fun x => Real.sqrt (c x)*test t x) 2 μ)
    (hi : ∀ t, Integrable (fun x => p x*div t x) μ)
    (hc : ∀ᵐ x ∂μ, 0 ≤ c x)
    (hb : BddAbove (Set.range (fun t : T =>
      -2*(∫ x, p x*div t x ∂μ)-(∫ x, c x*(test t x)^2 ∂μ)))) :
    ∃ g : Lp ℝ 2 μ,
      (∀ t, (∫ x, (Real.sqrt (c x)*g x)*test t x ∂μ) =
        -(∫ x, p x*div t x ∂μ)) ∧
      (∫ x, (g x)^2 ∂μ) = sSup (Set.range (fun t : T =>
        -2*(∫ x, p x*div t x ∂μ)-(∫ x, c x*(test t x)^2 ∂μ))) := by
  let j := weightedTestMap c test hm
  let l := weakTestFunctional p div hi
  have hnorm (t : T) := weightedTestMap_norm_sq c test hm hc t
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
  refine ⟨g, fun t => ?_, ?_⟩
  · have hh := hg t
    rw [L2.inner_def] at hh
    have heq : (∫ x, (Real.sqrt (c x)*g x)*test t x ∂μ) =
        ∫ x, inner ℝ (g x) ((j t) x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [(hm t).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]
      change _ = ((hm t).toLp _) x * g x
      rw [hx]
      ring
    exact heq.trans hh
  · rw [hr] at he
    rw [← he, ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    ext x
    change (g x)^2 = g x*g x
    ring
end
end LSV
