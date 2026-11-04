import LSV.PeriodicTestSmoothing
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open MeasureTheory Set
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- The actual second Fréchet derivative, evaluated on a repeated displacement. -/
def planarSecondDifferential (φ : ℝ × ℝ → ℝ) (x v w : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) x v w

/-- Taylor's formula for an actual smooth planar test; only the test is differentiated.
The deliberately nonoptimal constant makes the estimate independent of coordinates. -/
theorem planar_second_taylor_remainder
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (B : ℝ) (hB : ∀ z, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ B)
    (x y : ℝ × ℝ) :
    |φ y - φ x - fderiv ℝ φ x (y-x) -
      planarSecondDifferential φ x (y-x) (y-x) / 2| ≤ B * ‖y-x‖^3 / 2 := by
  let v := y-x
  let F : ℝ → ℝ := fun t => (1-t)^2 *
    iteratedFDeriv ℝ 3 φ (x+t • v) (fun _ => v)
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv
    (f:=φ) (x:=x) (y:=v) (n:=2) (fun t _ => (hφ.of_le (by simp)).contDiffAt)
  have he : φ y - φ x - fderiv ℝ φ x v -
      planarSecondDifferential φ x v v / 2 = (∫ t in (0:ℝ)..1, F t)/2 := by
    norm_num [Finset.sum_range_succ, iteratedFDeriv_two_apply,
      planarSecondDifferential, F, v, smul_eq_mul] at ht ⊢
    linarith
  have hF : Continuous F := by
    have hd := hφ.continuous_iteratedFDeriv (m:=3) (by simp)
    dsimp [F]
    fun_prop
  have hnorm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖F t‖ ≤ B*‖v‖^3 := by
    have hD := (iteratedFDeriv ℝ 3 φ (x+t • v)).le_opNorm (fun _ => v)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hD
    have hD' := hD.trans (mul_le_mul_of_nonneg_right (hB _) (by positivity))
    have hc : |(1-t)^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [ht.1,ht.2]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
    dsimp [F]
    rw [abs_mul]
    simp only [Real.norm_eq_abs] at hD'
    exact (mul_le_mul hc hD' (abs_nonneg _) zero_le_one).trans (by simp)
  have hI : ‖∫ t in (0:ℝ)..1, F t‖ ≤ B*‖v‖^3 := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (C:=B*‖v‖^3) (fun t ht =>
        hnorm t (by
          have ht' : t ∈ Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
          exact ⟨ht'.1.le,ht'.2⟩))
  change |φ y-φ x-fderiv ℝ φ x v-planarSecondDifferential φ x v v/2|≤_
  rw [he, abs_div]
  norm_num
  simpa only [Real.norm_eq_abs] using div_le_div_of_nonneg_right hI (by norm_num : (0:ℝ)≤2)

/-- Compact support provides the Taylor budget; no derivative bound on model
coefficients occurs in this statement. -/
theorem planar_compact_test_taylor_budget (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ z, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ B) ∧
      ∀ x y, |φ y-φ x-fderiv ℝ φ x (y-x)-
        planarSecondDifferential φ x (y-x) (y-x)/2| ≤ B*‖y-x‖^3/2 := by
  obtain ⟨B,hB,hbound⟩ := hc.exists_bound_iteratedFDeriv hφ 3
  exact ⟨B,hB,hbound 2 (by omega),planar_second_taylor_remainder φ hφ B
    (hbound 3 le_rfl)⟩

/-- Expansion of an actual planar linear differential on the coordinate basis. -/
theorem planar_linear_coordinates (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v = L (1,0)*v.1 + L (0,1)*v.2 := by
  have hv : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

/-- The first differential is exactly the pair of spatial test derivatives. -/
theorem planar_first_coordinates (φ : ℝ × ℝ → ℝ) (x v : ℝ × ℝ) :
    fderiv ℝ φ x v = partialX φ x*v.1 + partialY φ x*v.2 :=
  planar_linear_coordinates _ _

/-- Repeated differentiation of the actual first differential, evaluated on
constant directions. -/
theorem planar_second_partial_coordinates (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (x v w : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ φ z w) x v = planarSecondDifferential φ x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (show (∞:ℕ∞ω)+1≤∞ by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [planarSecondDifferential]

/-- The Hessian coefficients coincide with the existing spatial test jets;
the two mixed coefficients agree by symmetry of the second derivative. -/
theorem planar_second_coordinates (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (x v : ℝ × ℝ) :
    planarSecondDifferential φ x v v =
      partialX (partialX φ) x*v.1^2 +
      2*partialY (partialX φ) x*(v.1*v.2) +
      partialY (partialY φ) x*v.2^2 := by
  have hxx : partialX (partialX φ) x = planarSecondDifferential φ x (1,0) (1,0) :=
    planar_second_partial_coordinates φ hφ x (1,0) (1,0)
  have hyx : partialY (partialX φ) x = planarSecondDifferential φ x (0,1) (1,0) :=
    planar_second_partial_coordinates φ hφ x (0,1) (1,0)
  have hyy : partialY (partialY φ) x = planarSecondDifferential φ x (0,1) (0,1) :=
    planar_second_partial_coordinates φ hφ x (0,1) (0,1)
  have hs : planarSecondDifferential φ x (1,0) (0,1) =
      planarSecondDifferential φ x (0,1) (1,0) :=
    hφ.contDiffAt.isSymmSndFDerivAt (by simp) (1,0) (0,1)
  have hv : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
  rw [hxx,hyx,hyy]
  conv_lhs => rw [hv]
  simp only [planarSecondDifferential,map_add,map_smul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  unfold planarSecondDifferential at hs
  rw [hs]
  ring

end
end LSV
