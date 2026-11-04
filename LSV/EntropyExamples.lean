import LSV.CenteredIdentity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open scoped ContDiff

namespace LSV

/-- Non-vacuity witness: a genuinely price-dependent variance and a
nonconstant coupled density satisfy the primitive data assumptions. -/
noncomputable def coupledExample : TorusLSVData where
  Lx := 1
  Ly := 1
  hLx := by norm_num
  hLy := by norm_num
  p := fun z => 3+Real.sin (2*Real.pi*(z.1+z.2))
  V := fun z => 3+Real.sin (2*Real.pi*z.1)+Real.sin (2*Real.pi*z.2)
  rho := fun _ => 0
  a := fun _ => 1
  eta := fun _ => 1
  b := fun _ => 0
  sp := by fun_prop
  sV := by fun_prop
  srho := contDiff_const
  sa := contDiff_const
  seta := contDiff_const
  sb := contDiff_const
  pp := by intro z; linarith [Real.neg_one_le_sin (2*Real.pi*(z.1+z.2))]
  pV := by intro z; linarith [Real.neg_one_le_sin (2*Real.pi*z.1),Real.neg_one_le_sin (2*Real.pi*z.2)]
  pa := by intro x; norm_num
  peta := by intro y; norm_num
  per_p := by
    constructor
    · intro y x
      change 3+Real.sin (2*Real.pi*((x+1)+y)) = 3+Real.sin (2*Real.pi*(x+y))
      rw [show 2*Real.pi*((x+1)+y) = 2*Real.pi*(x+y)+2*Real.pi by ring,
        Real.sin_add_two_pi]
    · intro x y
      change 3+Real.sin (2*Real.pi*(x+(y+1))) = 3+Real.sin (2*Real.pi*(x+y))
      rw [show 2*Real.pi*(x+(y+1)) = 2*Real.pi*(x+y)+2*Real.pi by ring,
        Real.sin_add_two_pi]
  per_V := by
    constructor
    · intro y x
      change 3+Real.sin (2*Real.pi*(x+1))+Real.sin (2*Real.pi*y) = _
      rw [show 2*Real.pi*(x+1) = 2*Real.pi*x+2*Real.pi by ring,Real.sin_add_two_pi]
    · intro x y
      change 3+Real.sin (2*Real.pi*x)+Real.sin (2*Real.pi*(y+1)) = _
      rw [show 2*Real.pi*(y+1) = 2*Real.pi*y+2*Real.pi by ring,Real.sin_add_two_pi]
  per_rho := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  per_a := fun _ => rfl
  per_eta := fun _ => rfl
  per_b := fun _ => rfl

theorem coupledExample_variance_depends_on_price :
    coupledExample.V ((1/4:ℝ),0) ≠ coupledExample.V (0,0) := by
  change 3+Real.sin (2*Real.pi*(1/4))+Real.sin (2*Real.pi*0) ≠
    3+Real.sin (2*Real.pi*0)+Real.sin (2*Real.pi*0)
  rw [show 2*Real.pi*(1/4:ℝ) = Real.pi/2 by ring]
  norm_num

end LSV
