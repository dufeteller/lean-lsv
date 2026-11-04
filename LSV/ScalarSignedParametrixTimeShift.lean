import LSV.ScalarCurveTimeShift
import LSV.ScalarFrozenSignedParametrix

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

def signedParabolicTimeShift (F : SignedParabolicKernel) (r : ℝ) : SignedParabolicKernel :=
  fun w=>F ((r+w.1.1,r+w.1.2),w.2)

/-- Exact translation of the actual convolution integrals. This holds before
any integrability or convergence theorem is invoked. -/
theorem signedParabolicConvolution_timeShift (F G : SignedParabolicKernel) (r : ℝ) :
    signedParabolicConvolution (signedParabolicTimeShift F r) (signedParabolicTimeShift G r)=
      signedParabolicTimeShift (signedParabolicConvolution F G) r := by
  funext w
  change (∫u in w.1.1..w.1.2,∫z,F ((r+w.1.1,r+u),(w.2.1,z))*
    G ((r+u,r+w.1.2),(z,w.2.2)))=
      ∫u in (r+w.1.1)..(r+w.1.2),∫z,F ((r+w.1.1,u),(w.2.1,z))*G ((u,r+w.1.2),(z,w.2.2))
  exact intervalIntegral.integral_comp_add_left
    (fun u=>∫z,F ((r+w.1.1,u),(w.2.1,z))*G ((u,r+w.1.2),(z,w.2.2))) r

theorem signedParabolicPicard_timeShift (F G : SignedParabolicKernel) (r : ℝ) (n : ℕ) :
    signedParabolicPicard (signedParabolicTimeShift F r) (signedParabolicTimeShift G r) n=
      signedParabolicTimeShift (signedParabolicPicard F G n) r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [signedParabolicPicard,ih,signedParabolicConvolution_timeShift]

theorem signedPicardKernel_timeShift (F G : SignedParabolicKernel) (r : ℝ) :
    signedPicardKernel (signedParabolicTimeShift F r) (signedParabolicTimeShift G r)=
      signedParabolicTimeShift (signedPicardKernel F G) r := by
  funext w
  simp only [signedPicardKernel,signedParabolicPicard_timeShift,signedParabolicTimeShift]

/-- The actual summed scalar parametrix commutes exactly with translation
of the original coefficient in time. No candidate-kernel identity is assumed. -/
theorem scalarSignedParametrix_timeShift (a : ℝ × ℝ → ℝ) (r s t x y : ℝ) :
    scalarSignedParametrix (scalarTimeShiftCoefficient a r) ((s,t),(x,y))=
      scalarSignedParametrix a ((r+s,r+t),(x,y)) := by
  have hG : scalarFrozenSignedKernel (scalarTimeShiftCoefficient a r)=
      signedParabolicTimeShift (scalarFrozenSignedKernel a) r := by
    funext w
    exact scalarTerminalFrozenGaussian_timeShift a r w.1.1 w.1.2 w.2.1 w.2.2
  have hH : scalarFrozenSignedDefect (scalarTimeShiftCoefficient a r)=
      signedParabolicTimeShift (scalarFrozenSignedDefect a) r := by
    funext w
    exact scalarTerminalDefect_timeShift a r w.1.1 w.1.2 w.2.1 w.2.2
  simp only [scalarSignedParametrix,hG,hH,signedPicardKernel_timeShift,signedParabolicTimeShift]

end
end LSV
