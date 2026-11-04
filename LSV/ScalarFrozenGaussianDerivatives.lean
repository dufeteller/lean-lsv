import LSV.ScalarFrozenGaussian

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarGaussianFirst (m V z : ℝ) : ℝ :=
  -(z-m)/V*gaussianPDFReal m (Real.toNNReal V) z

def scalarGaussianSecond (m V z : ℝ) : ℝ :=
  ((z-m)^2/V^2-1/V)*gaussianPDFReal m (Real.toNNReal V) z

theorem scalarGaussian_hasDerivAt (m V z : ℝ) (hV : 0<V) :
    HasDerivAt (gaussianPDFReal m (Real.toNNReal V)) (scalarGaussianFirst m V z) z := by
  have hd := ((((hasDerivAt_id z).sub_const m).pow 2).neg.div_const (2*V)).exp
    |>.const_mul (Real.sqrt (2*Real.pi*V))⁻¹
  convert hd using 1
  · ext y
    simp only [gaussianPDFReal,Real.coe_toNNReal _ hV.le,Pi.neg_apply,Pi.pow_apply,id_eq]
  · simp only [scalarGaussianFirst,gaussianPDFReal,Real.coe_toNNReal _ hV.le,
      Nat.cast_ofNat,pow_one,mul_one,Pi.neg_apply,Pi.pow_apply,id_eq,Nat.reduceSub]
    ring

theorem scalarGaussianFirst_hasDerivAt (m V z : ℝ) (hV : 0<V) :
    HasDerivAt (scalarGaussianFirst m V) (scalarGaussianSecond m V z) z := by
  have hd := (((hasDerivAt_id z).sub_const m).neg.div_const V).mul
    (scalarGaussian_hasDerivAt m V z hV)
  convert hd using 1
  · rfl
  · simp only [scalarGaussianFirst,scalarGaussianSecond,Pi.neg_apply,id_eq]
    ring

theorem scalarGaussian_deriv (m V : ℝ) (hV : 0<V) :
    deriv (gaussianPDFReal m (Real.toNNReal V))=scalarGaussianFirst m V := by
  funext z
  exact (scalarGaussian_hasDerivAt m V z hV).deriv

theorem scalarGaussian_deriv_two (m V : ℝ) (hV : 0<V) :
    deriv (deriv (gaussianPDFReal m (Real.toNNReal V)))=scalarGaussianSecond m V := by
  rw [scalarGaussian_deriv m V hV]
  funext z
  exact (scalarGaussianFirst_hasDerivAt m V z hV).deriv

/-- Backward parametrix kernel: variance is frozen at the terminal point y.
The source-coordinate Gaussian has centre y+A/2, yielding the original
backward operator (a/2)(partial_xx-partial_x). -/
def scalarTerminalFrozenGaussian (a : ℝ × ℝ → ℝ) (s t x y : ℝ) : ℝ :=
  gaussianPDFReal (y+scalarFrozenVariance a s t y/2)
    (Real.toNNReal (scalarFrozenVariance a s t y)) x

theorem scalarTerminalFrozenGaussian_forward_formula (a : ℝ × ℝ → ℝ) (s t x y : ℝ) :
    scalarTerminalFrozenGaussian a s t x y=
      gaussianPDFReal (x-scalarFrozenVariance a s t y/2)
        (Real.toNNReal (scalarFrozenVariance a s t y)) y := by
  simp only [scalarTerminalFrozenGaussian,gaussianPDFReal]
  congr 2
  congr 1
  ring

theorem scalarTerminalFrozenGaussian_hasDerivAt_source
    (a : ℝ × ℝ → ℝ) (s t x y : ℝ) (hA : 0<scalarFrozenVariance a s t y) :
    HasDerivAt (fun z=>scalarTerminalFrozenGaussian a s t z y)
      (scalarGaussianFirst (y+scalarFrozenVariance a s t y/2)
        (scalarFrozenVariance a s t y) x) x :=
  scalarGaussian_hasDerivAt _ _ _ hA

theorem scalarTerminalFrozenGaussian_deriv_two_source
    (a : ℝ × ℝ → ℝ) (s t y : ℝ) (hA : 0<scalarFrozenVariance a s t y) :
    deriv (deriv (fun x=>scalarTerminalFrozenGaussian a s t x y))=
      scalarGaussianSecond (y+scalarFrozenVariance a s t y/2)
        (scalarFrozenVariance a s t y) :=
  scalarGaussian_deriv_two _ _ hA

end
end LSV
