import LSV.LpFunctionalRepresentation
import LSV.WeightedWeakDerivative

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- The image in Lq of the actual test functions, with no weight and no
choice of representative beyond the canonical Lp quotient. -/
def lpTestMap (q : ℝ≥0∞) (test : T →ₗ[ℝ] (Ω → ℝ))
    (hm : ∀ t, MemLp (test t) q μ) : T →ₗ[ℝ] Lp ℝ q μ where
  toFun t := (hm t).toLp (test t)
  map_add' t u := by
    apply Lp.ext
    filter_upwards [(hm (t+u)).coeFn_toLp, (hm t).coeFn_toLp,
      (hm u).coeFn_toLp, Lp.coeFn_add ((hm t).toLp _) ((hm u).toLp _)] with x ha hb hc hd
    rw [ha, hd]
    simp only [Pi.add_apply]
    rw [hb, hc]
    simp only [map_add, Pi.add_apply]
  map_smul' c t := by
    apply Lp.ext
    filter_upwards [(hm (c • t)).coeFn_toLp, (hm t).coeFn_toLp,
      Lp.coeFn_smul c ((hm t).toLp _)] with x ha hb hc
    simp only [RingHom.id_apply]
    rw [ha, hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hb]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]

/-- A distribution bounded in the exact conjugate Lq norm has an actual Lr
weak derivative. The derivative is constructed by Hahn--Banach and
Radon--Nikodym, and its r-power budget is preserved without replacing r by a
smaller exponent. A finite local cylinder suffices for this theorem. -/
theorem lp_weak_derivative_of_test_bound [IsFiniteMeasure μ]
    (r s : ℝ) (hrs : r.HolderConjugate s) [Fact (1 ≤ ENNReal.ofReal s)]
    (p : Ω → ℝ) (test div : T →ₗ[ℝ] (Ω → ℝ))
    (htm : ∀ t, Measurable (test t))
    (htb : ∀ t, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |test t z| ≤ C)
    (hm : ∀ t, MemLp (test t) (ENNReal.ofReal s) μ)
    (hi : ∀ t, Integrable (fun z => p z*div t z) μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ t, |∫ z, p z*div t z ∂μ| ≤ B*‖(hm t).toLp (test t)‖) :
    ∃ D : Ω → ℝ, Measurable D ∧ Integrable D μ ∧
      MemLp D (ENNReal.ofReal r) μ ∧
      Integrable (fun z => |D z|^r) μ ∧ (∫ z, |D z|^r ∂μ) ≤ B^r ∧
      ∀ t, (∫ z, D z*test t z ∂μ) = -(∫ z, p z*div t z ∂μ) := by
  let j := lpTestMap (μ:=μ) (ENNReal.ofReal s) test hm
  let l := weakTestFunctional (μ:=μ) p div hi
  have hl : ∀ t, ‖l t‖ ≤ B*‖j t‖ := by
    intro t
    change ‖-(∫ z, p z*div t z ∂μ)‖ ≤ B*‖(hm t).toLp (test t)‖
    simpa only [norm_neg, Real.norm_eq_abs] using hb t
  obtain ⟨D,hDm,hD,hDr,hDri,hDb,hrep⟩ :=
    mapped_lp_functional_representation μ r s hrs j l B hB hl
  exact ⟨D,hDm,hD,hDr,hDri,hDb,fun t => hrep t (test t) (htm t) (htb t) (hm t) rfl⟩

end
end LSV
