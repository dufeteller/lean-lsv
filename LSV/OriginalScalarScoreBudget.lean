import LSV.ScalarScoreAllMoments
import LSV.OriginalLocalVarianceApproximation
import Mathlib.Analysis.Calculus.Deriv.Shift

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Original weak derivative bounds give one score constant for every concrete
smoothed/periodised coefficient and every compatible scalar curve. No score
budget is supplied. The arbitrary translation includes the passage from
centred coordinates to the integration rectangle. This is not an existence
theorem for those curves. -/
theorem original_scalar_uniform_score_budget
    (T amin amax K p : ℝ) (hmin : 0<amin) (hab : amin≤amax) (hK : 0≤K) (hp : 0<p)
    (a D DD : ℝ × ℝ → ℝ) (ham : Measurable a) (hDm : Measurable D) (hDDm : Measurable DD)
    (ha : ∀ t∈Icc 0 T, ∀ x, amin≤a (t,x) ∧ a (t,x)≤amax)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x => a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x))) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, ∀ r : ℝ, ∀ g : SmoothPeriodicScalarCurve,
      g.a=(fun z => originalLocalVarianceApproximation T amin n a (z.1,z.2-r)) →
      ∀ t∈Ioc 0 g.T,
      (∫ x in Icc 0 g.initial.Lx, g.q (t,x)*|scalarTimeScore g.q (t,x)|^p)≤
        C*(1+(1/t)^(p/2)) := by
  obtain ⟨-,-,hval,⟨Kd,hKd,hder⟩,-⟩ := originalLocalVarianceApproximation_properties
    T amin amax K hmin hab hK a D DD ham hDm hDDm ha hb hsec
  obtain ⟨C,hC,hscore⟩ := SmoothPeriodicScalarCurve.scalar_score_uniform_constant
    amin Kd p hmin hKd hp
  refine ⟨C,hC,?_⟩
  intro n r g hcompat t ht
  apply hscore g _ _ t ht
  · intro s _ x
    rw [hcompat]
    exact (hval n (s,x-r)).1
  · intro s _ x
    rw [hcompat]
    have hd : deriv (fun y => originalLocalVarianceApproximation T amin n a (s,y-r))=
        (fun y => deriv (fun z => originalLocalVarianceApproximation T amin n a (s,z)) (y-r)) :=
      funext (fun y => deriv_comp_sub_const
        (fun z => originalLocalVarianceApproximation T amin n a (s,z)) r y)
    rw [hd,deriv_comp_sub_const]
    exact hder n s (x-r)

end
end LSV
