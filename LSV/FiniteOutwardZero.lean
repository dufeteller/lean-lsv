import LSV.FiniteOutwardSphere
import FixedPointTheorems.brouwer

open MeasureTheory Set Metric
open scoped Topology ContDiff
namespace LSV
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Finite outward-sphere zero lemma, derived from the fully proved and
kernel-audited vendored Brouwer theorem. No fixed-point principle or zero
of the residual is supplied as a hypothesis. The norm is the coefficient
space's actual norm; the radial pairing is the explicit finite dot product. -/
theorem finite_outward_sphere_zero (Φ : (ι → ℝ) → (ι → ℝ)) (hΦ : Continuous Φ)
    (R : ℝ) (hR : 0 < R)
    (hout : ∀ x : ι → ℝ, ‖x‖=R → 0 < ∑ i, x i*Φ x i) :
    ∃ x : ι → ℝ, ‖x‖ ≤ R ∧ Φ x=0 := by
  by_contra hnone
  have hne : ∀ x : ι → ℝ, x ∈ closedBall 0 R → Φ x ≠ 0 := by
    intro x hx hz
    apply hnone
    exact ⟨x,by simpa only [mem_closedBall_zero_iff] using hx,hz⟩
  have hn (x : closedBall (0 : ι → ℝ) R) :
      ‖(-R/‖Φ x.1‖) • Φ x.1‖=R := by
    have hp := norm_pos_iff.mpr (hne x.1 x.2)
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_neg (neg_neg_of_pos hR),abs_of_pos hp]
    field_simp
  let f : C(closedBall (0 : ι → ℝ) R,closedBall (0 : ι → ℝ) R) := {
    toFun := fun x => ⟨(-R/‖Φ x.1‖) • Φ x.1,by
      rw [mem_closedBall_zero_iff,hn x]⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact (continuous_const.div ((hΦ.comp continuous_subtype_val).norm)
        (fun x => norm_ne_zero_iff.mpr (hne x.1 x.2))).smul (hΦ.comp continuous_subtype_val)
  }
  obtain ⟨x,hx⟩ := brouwer_fixed_point (closedBall (0 : ι → ℝ) R)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
    ⟨0,by simpa using hR.le⟩ f
  have hxeq : (-R/‖Φ x.1‖) • Φ x.1=x.1 := congrArg Subtype.val hx
  have hxR : ‖x.1‖=R := by rw [← hxeq]; exact hn x
  have hdot := hout x.1 hxR
  have hsum : 0 < ∑ i, (Φ x.1 i)^2 := by
    have hi : ∃ i, Φ x.1 i ≠ 0 := by
      by_contra! hi
      apply hne x.1 x.2
      funext i
      exact hi i
    obtain ⟨i,hi⟩ := hi
    exact (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (Φ x.1 j)) (Finset.mem_univ i))
  have hscale : -R/‖Φ x.1‖ < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hR) (norm_pos_iff.mpr (hne x.1 x.2))
  have hdotEq : (∑ i, x.1 i*Φ x.1 i)=(-R/‖Φ x.1‖)*(∑ i, (Φ x.1 i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he := congrFun hxeq i
    change (-R/‖Φ x.1‖)*Φ x.1 i=x.1 i at he
    rw [← he]
    ring
  rw [hdotEq] at hdot
  linarith [mul_neg_of_neg_of_pos hscale hsum]
end
end LSV
