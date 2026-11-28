import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic

open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LSV
noncomputable section

variable {X Z Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Partial iterated derivatives depend smoothly on both the point and
the parameter. The total regularity cost is precisely the derivative order. -/
theorem contDiff_partial_iteratedFDeriv (F : X × Z → Y) (k m : ℕ)
    (hF : ContDiff ℝ (m+k) F) :
    ContDiff ℝ m (fun p : X × Z => iteratedFDeriv ℝ k (fun x => F (x,p.2)) p.1) := by
  induction k generalizing m with
  | zero =>
      have hh : ContDiff ℝ m F := by simpa only [Nat.cast_zero, add_zero] using hF
      change ContDiff ℝ m (((continuousMultilinearCurryFin0 ℝ X Y).symm :
        Y →L[ℝ] X [×0]→L[ℝ] Y) ∘ F)
      exact hh.continuousLinearMap_comp
        ((continuousMultilinearCurryFin0 ℝ X Y).symm : Y →L[ℝ] X [×0]→L[ℝ] Y)
  | succ k ih =>
      have hk := ih (m+1) (by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, add_assoc,
          add_comm, add_left_comm] using hF)
      have hu : ContDiff ℝ (m+1)
          (Function.uncurry (fun (p : X × Z) (x : X) =>
            iteratedFDeriv ℝ k (fun y => F (y,p.2)) x)) :=
        hk.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
      have hd : ContDiff ℝ m
          (fun p : X × Z => fderiv ℝ
            (fun x => iteratedFDeriv ℝ k (fun y => F (y,p.2)) x) p.1) :=
        hu.fderiv contDiff_fst (by simp)
      change ContDiff ℝ m
        (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => X) Y).symm :
          (X →L[ℝ] X [×k]→L[ℝ] Y) →L[ℝ] X [×(k+1)]→L[ℝ] Y) ∘
          (fun p : X × Z => fderiv ℝ
            (fun x => iteratedFDeriv ℝ k (fun y => F (y,p.2)) x) p.1))
      exact hd.continuousLinearMap_comp
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => X) Y).symm :
          (X →L[ℝ] X [×k]→L[ℝ] Y) →L[ℝ] X [×(k+1)]→L[ℝ] Y)

/-- Joint continuity of all partial derivatives up to the available order. -/
theorem continuous_partial_iteratedFDeriv (F : X × Z → Y) (n k : ℕ)
    (hF : ContDiff ℝ n F) (hk : k ≤ n) :
    Continuous (fun p : X × Z => iteratedFDeriv ℝ k (fun x => F (x,p.2)) p.1) := by
  have hFk : ContDiff ℝ k F := hF.of_le (by exact_mod_cast hk)
  exact (contDiff_partial_iteratedFDeriv F k 0 (by simpa using hFk)).continuous

/-- The norm of a partial derivative is jointly continuous, so its
two-variable integral is formed from an actual measurable function. -/
theorem continuous_norm_partial_iteratedFDeriv (F : X × Z → Y) (n k : ℕ)
    (hF : ContDiff ℝ n F) (hk : k ≤ n) :
    Continuous (fun p : X × Z => ‖iteratedFDeriv ℝ k (fun x => F (x,p.2)) p.1‖) :=
  (continuous_partial_iteratedFDeriv F n k hF hk).norm

end
end LSV
