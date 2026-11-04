import LSV.ScalarFrozenGaussianDerivatives
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Elementary expression of the backward log-price Gaussian. The
variance is an ordinary real variable for differentiating in that variable. -/
def scalarBackwardGaussian (A x y : ℝ) : ℝ :=
  (Real.sqrt (2*Real.pi*A))⁻¹ * Real.exp (-((x-y-A/2)^2)/(2*A))

theorem scalarBackwardGaussian_eq_pdf (A x y : ℝ) (hA : 0≤A) :
    scalarBackwardGaussian A x y=gaussianPDFReal (y+A/2) A.toNNReal x := by
  simp only [scalarBackwardGaussian,gaussianPDFReal,Real.coe_toNNReal _ hA]
  congr 2
  congr 1
  ring

theorem scalarGaussian_prefactor_hasDerivAt (A : ℝ) (hA : 0<A) :
    HasDerivAt (fun u : ℝ => (Real.sqrt (2*Real.pi*u))⁻¹)
      (-((Real.sqrt (2*Real.pi*A))⁻¹)/(2*A)) A := by
  have hp : 0<2*Real.pi*A := by positivity
  have hs : Real.sqrt (2*Real.pi*A)≠0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have hd := (((hasDerivAt_id A).const_mul (2*Real.pi)).sqrt (ne_of_gt hp)).inv hs
  convert hd using 1
  · rfl
  · simp only [id_eq,mul_one]
    have he := Real.sq_sqrt hp.le
    rw [he]
    field_simp [hs,ne_of_gt hA,Real.pi_ne_zero]
    <;> ring

/-- Exact variance derivative of the explicit Gaussian, including the
minus-half-variance drift. -/
theorem scalarBackwardGaussian_hasDerivAt_variance
    (A x y : ℝ) (hA : 0<A) :
    HasDerivAt (fun u => scalarBackwardGaussian u x y)
      (((x-y)^2/(2*A^2)-1/(2*A)-1/8)*scalarBackwardGaussian A x y) A := by
  have hAn : A≠0 := ne_of_gt hA
  have hf := (((hasDerivAt_const A (x-y)).sub ((hasDerivAt_id A).div_const 2)).pow 2).neg
  have hd := (hf.div ((hasDerivAt_id A).const_mul 2) (by positivity : 2*A≠0)).exp
  have he : HasDerivAt (fun u : ℝ => Real.exp (-((x-y-u/2)^2)/(2*u)))
      (((x-y)^2/(2*A^2)-1/8)*Real.exp (-((x-y-A/2)^2)/(2*A))) A := by
    convert hd using 1
    · rfl
    · simp only [Pi.neg_apply,Pi.pow_apply,Pi.sub_apply,Pi.div_apply,id_eq,
        Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
      field_simp [hAn]
      <;> ring
  have hh := (scalarGaussian_prefactor_hasDerivAt A hA).mul he
  convert hh using 1
  · rfl
  · dsimp only [scalarBackwardGaussian]
    ring

/-- The same variance derivative written using the actual first and
second source-coordinate derivatives. -/
theorem scalarBackwardGaussian_variance_generator (A x y : ℝ) (hA : 0<A) :
    ((x-y)^2/(2*A^2)-1/(2*A)-1/8)*scalarBackwardGaussian A x y=
      (scalarGaussianSecond (y+A/2) A x-scalarGaussianFirst (y+A/2) A x)/2 := by
  rw [scalarBackwardGaussian_eq_pdf A x y hA.le]
  simp only [scalarGaussianSecond,scalarGaussianFirst]
  field_simp
  <;> ring

end
end LSV
