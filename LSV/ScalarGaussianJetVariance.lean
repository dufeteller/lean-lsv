import LSV.ScalarGaussianVarianceDerivative
import LSV.ScalarFrozenGaussianHigherDerivatives

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarBackwardGaussianFirst (A x y : ℝ) : ℝ :=
  -(x-y-A/2)/A*scalarBackwardGaussian A x y

def scalarBackwardGaussianSecond (A x y : ℝ) : ℝ :=
  ((x-y-A/2)^2/A^2-1/A)*scalarBackwardGaussian A x y

theorem scalarBackwardGaussianFirst_eq (A x y : ℝ) (hA : 0≤A) :
    scalarBackwardGaussianFirst A x y=scalarGaussianFirst (y+A/2) A x := by
  rw [scalarBackwardGaussianFirst,scalarBackwardGaussian_eq_pdf A x y hA]
  unfold scalarGaussianFirst
  ring

theorem scalarBackwardGaussianSecond_eq (A x y : ℝ) (hA : 0≤A) :
    scalarBackwardGaussianSecond A x y=scalarGaussianSecond (y+A/2) A x := by
  rw [scalarBackwardGaussianSecond,scalarBackwardGaussian_eq_pdf A x y hA]
  unfold scalarGaussianSecond
  ring

theorem scalarBackwardGaussian_contDiffOn_variance (x y : ℝ) :
    ContDiffOn ℝ ∞ (fun A => scalarBackwardGaussian A x y) (Ioi 0) := by
  intro A hA
  change 0<A at hA
  apply ContDiffAt.contDiffWithinAt
  unfold scalarBackwardGaussian
  fun_prop (disch := positivity)

theorem scalarBackwardGaussianFirst_contDiffOn_variance (x y : ℝ) :
    ContDiffOn ℝ ∞ (fun A => scalarBackwardGaussianFirst A x y) (Ioi 0) := by
  have hg := scalarBackwardGaussian_contDiffOn_variance x y
  unfold scalarBackwardGaussianFirst
  apply ContDiffOn.mul _ hg
  intro A hA
  change 0<A at hA
  apply ContDiffAt.contDiffWithinAt
  fun_prop (disch := exact ne_of_gt hA)

theorem scalarBackwardGaussianSecond_contDiffOn_variance (x y : ℝ) :
    ContDiffOn ℝ ∞ (fun A => scalarBackwardGaussianSecond A x y) (Ioi 0) := by
  have hg := scalarBackwardGaussian_contDiffOn_variance x y
  unfold scalarBackwardGaussianSecond
  apply ContDiffOn.mul _ hg
  intro A hA
  change 0<A at hA
  apply ContDiffAt.contDiffWithinAt
  fun_prop (disch := positivity)

/-- The variance derivative of the first source jet is half the
difference of the true third and second source jets. -/
theorem scalarBackwardGaussianFirst_hasDerivAt_variance
    (A x y : ℝ) (hA : 0<A) :
    HasDerivAt (fun u => scalarBackwardGaussianFirst u x y)
      ((scalarGaussianThird (y+A/2) A x-scalarGaussianSecond (y+A/2) A x)/2) A := by
  have hAn : A≠0 := ne_of_gt hA
  have hc := ((hasDerivAt_const A (x-y)).sub ((hasDerivAt_id A).div_const 2)).neg.div
    (hasDerivAt_id A) hAn
  have hd := hc.mul (scalarBackwardGaussian_hasDerivAt_variance A x y hA)
  convert hd using 1
  · rfl
  · simp only [Pi.neg_apply,Pi.sub_apply,Pi.div_apply,id_eq,
      scalarBackwardGaussian_eq_pdf A x y hA.le,scalarGaussianThird,scalarGaussianSecond]
    field_simp [hAn]
    <;> ring

/-- The variance derivative of the second source jet is half the
difference of the true fourth and third source jets. -/
theorem scalarBackwardGaussianSecond_hasDerivAt_variance
    (A x y : ℝ) (hA : 0<A) :
    HasDerivAt (fun u => scalarBackwardGaussianSecond u x y)
      ((scalarGaussianFourth (y+A/2) A x-scalarGaussianThird (y+A/2) A x)/2) A := by
  have hAn : A≠0 := ne_of_gt hA
  have hc := ((((hasDerivAt_const A (x-y)).sub ((hasDerivAt_id A).div_const 2)).pow 2).div
    ((hasDerivAt_id A).pow 2) (pow_ne_zero 2 hAn)).sub
    ((hasDerivAt_const A (1:ℝ)).div (hasDerivAt_id A) hAn)
  have hd := hc.mul (scalarBackwardGaussian_hasDerivAt_variance A x y hA)
  convert hd using 1
  · rfl
  · simp only [Pi.neg_apply,Pi.sub_apply,Pi.div_apply,Pi.pow_apply,id_eq,
      Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,
      scalarBackwardGaussian_eq_pdf A x y hA.le,scalarGaussianFourth,scalarGaussianThird]
    field_simp [hAn]
    <;> ring

end
end LSV
