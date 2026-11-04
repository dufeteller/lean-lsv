import LSV.FactorGaussianRiccati
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false
namespace LSV
noncomputable section

def factorPeriodicF (ω y : ℝ) : ℝ := Real.sin (ω*y)/ω
def factorPeriodicU (ω y : ℝ) : ℝ := 1+(factorPeriodicF ω y)^2
def factorPeriodicU₁ (ω y : ℝ) : ℝ := 2*factorPeriodicF ω y*Real.cos (ω*y)
def factorPeriodicU₂ (ω y : ℝ) : ℝ := 2*((Real.cos (ω*y))^2-(Real.sin (ω*y))^2)

theorem factorPeriodicF_derivative (ω y : ℝ) (hω : ω≠0) :
    HasDerivAt (factorPeriodicF ω) (Real.cos (ω*y)) y := by
  have hh := (((hasDerivAt_id y).const_mul ω).sin).div_const ω
  convert hh using 1
  · rfl
  · simp only [id_eq,mul_one]; field_simp

theorem factorPeriodicU_derivatives (ω y : ℝ) (hω : ω≠0) :
    HasDerivAt (factorPeriodicU ω) (factorPeriodicU₁ ω y) y ∧
    HasDerivAt (factorPeriodicU₁ ω) (factorPeriodicU₂ ω y) y := by
  have hF := factorPeriodicF_derivative ω y hω
  have hcos := ((hasDerivAt_id y).const_mul ω).cos
  constructor
  · change HasDerivAt (fun z => 1+(factorPeriodicF ω z)^2)
      (2*factorPeriodicF ω y*Real.cos (ω*y)) y
    convert (hF.pow 2).const_add 1 using 1 <;> ring
  · convert (hF.const_mul 2).mul hcos using 1
    · rfl
    · simp only [id_eq,mul_one,factorPeriodicU₂,factorPeriodicF]
      field_simp
      <;> ring

theorem factorPeriodicU_positive (ω y : ℝ) : 0<factorPeriodicU ω y := by
  dsimp [factorPeriodicU]; positivity

theorem factorPeriodicU_periodic (ω : ℝ) (hω : ω≠0) :
    Function.Periodic (factorPeriodicU ω) (Real.pi/ω) := by
  intro y
  have he : ω*(y+Real.pi/ω)=ω*y+Real.pi := by field_simp <;> ring
  simp only [factorPeriodicU,factorPeriodicF,he,Real.sin_add_pi]
  ring

theorem factorPeriodicU_gradient_bound (ω y : ℝ) :
    (factorPeriodicU₁ ω y)^2 ≤ 4*factorPeriodicU ω y := by
  have hc := Real.cos_sq_le_one (ω*y)
  have hh := mul_le_mul_of_nonneg_left hc (sq_nonneg (factorPeriodicF ω y))
  dsimp [factorPeriodicU₁,factorPeriodicU]
  nlinarith

theorem factorPeriodicU_second_bound (ω y : ℝ) :
    |factorPeriodicU₂ ω y|≤2 := by
  have hc := Real.cos_sq_le_one (ω*y)
  have hs := Real.sin_sq_le_one (ω*y)
  rw [abs_le]
  dsimp [factorPeriodicU₂]
  constructor <;> nlinarith [sq_nonneg (Real.cos (ω*y)),sq_nonneg (Real.sin (ω*y))]

theorem factorPeriodicU_upper (ω y : ℝ) (hω : 0<ω) :
    factorPeriodicU ω y≤1+y^2 := by
  have hs := Real.abs_sin_le_abs (x := ω*y)
  rw [abs_mul,abs_of_pos hω] at hs
  have hF : |factorPeriodicF ω y|≤|y| := by
    dsimp [factorPeriodicF]
    rw [abs_div,abs_of_pos hω]
    exact (div_le_iff₀ hω).mpr (by nlinarith)
  dsimp [factorPeriodicU]
  nlinarith [sq_abs (factorPeriodicF ω y),sq_abs y,abs_nonneg (factorPeriodicF ω y)]

theorem factorPeriodicU_lower (ω y : ℝ) (hω : 0<ω)
    (hy : |ω*y|≤Real.pi/2) :
    (2/Real.pi)^2*y^2≤factorPeriodicU ω y := by
  have hs := Real.mul_abs_le_abs_sin hy
  rw [abs_mul,abs_of_pos hω] at hs
  have hF : (2/Real.pi)*|y|≤|factorPeriodicF ω y| := by
    dsimp [factorPeriodicF]
    rw [abs_div,abs_of_pos hω]
    apply (le_div_iff₀ hω).mpr
    nlinarith
  have hp : 0≤2/Real.pi := by positivity
  have hsq := mul_self_le_mul_self (mul_nonneg hp (abs_nonneg y)) hF
  dsimp [factorPeriodicU]
  nlinarith [sq_abs (factorPeriodicF ω y),sq_abs y]

/-- Uniform generator and carré-du-champ bounds once the one-sided drift
estimate is expressed on this test. This does not assume a bound on |b|. -/
theorem factorPeriodicU_generator_bounds (ω y b η ηmax Cd : ℝ)
    (hη : 0≤η) (hηmax : η≤ηmax)
    (hb : b*factorPeriodicU₁ ω y≤Cd*factorPeriodicU ω y) :
    b*factorPeriodicU₁ ω y+η^2*factorPeriodicU₂ ω y/2≤
      (Cd+ηmax^2)*factorPeriodicU ω y ∧
    η^2*(factorPeriodicU₁ ω y)^2≤4*ηmax^2*factorPeriodicU ω y := by
  have hηsq : η^2≤ηmax^2 := by nlinarith
  have hU : 1≤factorPeriodicU ω y := by
    dsimp [factorPeriodicU]; nlinarith [sq_nonneg (factorPeriodicF ω y)]
  have hUpos := (factorPeriodicU_positive ω y).le
  have hsecond := (abs_le.mp (factorPeriodicU_second_bound ω y)).2
  have hdiff := mul_le_mul_of_nonneg_left hsecond (sq_nonneg η)
  have hmax := mul_le_mul_of_nonneg_left hU (sq_nonneg ηmax)
  have hgrad := mul_le_mul_of_nonneg_left (factorPeriodicU_gradient_bound ω y) (sq_nonneg η)
  have hscale := mul_le_mul_of_nonneg_right hηsq (show 0≤4*factorPeriodicU ω y by positivity)
  constructor <;> nlinarith
end
end LSV
