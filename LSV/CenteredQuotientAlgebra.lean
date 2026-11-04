import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace LSV

/-- Algebra behind the centered quotient derivative. It explicitly includes
the p=0 and A=0 conventions, so positivity of the joint density is unnecessary. -/
theorem centered_quotient_derivative_identity
    (q dq V Vx p D A B C : ℝ) (hq : q ≠ 0) (hV : V ≠ 0)
    (hz : p=0 → D=0) :
    (((dq*(V*p)+q*(Vx*p+V*D))*A-(q*(V*p))*(B+C))/A^2)-
      (dq/q+Vx/V-B/A)*(q*(V*p)/A) =
        (q*(V*p)/A)*(D/p-C/A) := by
  by_cases hA : A=0
  · simp [hA]
  by_cases hp : p=0
  · simp [hp,hz hp]
  field_simp
  <;> ring

/-- Centered Fisher energy, including the zero-flux case. -/
theorem centered_flux_energy_identity (a F c : ℝ) :
    (F*c)^2/(F/a)=a*F*c^2 := by
  by_cases hF : F=0
  · simp [hF]
  by_cases ha : a=0
  · simp [ha]
  field_simp
  <;> ring

end LSV
