import LSV.ContinuousTorusMomentControl

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false

namespace LSV
noncomputable section

/-- First quotient a function periodic in the second real coordinate. -/
def unitPeriodicLiftX (G : ℝ × ℝ → ℝ)
    (hy : ∀ x, Function.Periodic (fun y => G (x,y)) 1) : ℝ → UnitAddCircle → ℝ :=
  fun x => (hy x).lift

theorem unitPeriodicLiftX_periodic (G : ℝ × ℝ → ℝ)
    (hx : ∀ y, Function.Periodic (fun x => G (x,y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => G (x,y)) 1) :
    Function.Periodic (unitPeriodicLiftX G hy) 1 := by
  intro x
  funext y
  induction y using Quotient.inductionOn with
  | h y => exact hx y x

def unitPeriodicLift (G : ℝ × ℝ → ℝ)
    (hx : ∀ y, Function.Periodic (fun x => G (x,y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => G (x,y)) 1) : UnitAddCircle × UnitAddCircle → ℝ :=
  fun z => (unitPeriodicLiftX_periodic G hx hy).lift z.1 z.2

theorem unitPeriodicLift_coe (G : ℝ × ℝ → ℝ)
    (hx : ∀ y, Function.Periodic (fun x => G (x,y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => G (x,y)) 1) (x y : ℝ) :
    unitPeriodicLift G hx hy ((x : UnitAddCircle),(y : UnitAddCircle))=G (x,y) := rfl

/-- Joint continuity is descended through the product of the actual open
quotient maps. Separate continuity is not substituted for joint continuity. -/
theorem unitPeriodicLift_continuous (G : ℝ × ℝ → ℝ) (hG : Continuous G)
    (hx : ∀ y, Function.Periodic (fun x => G (x,y)) 1)
    (hy : ∀ x, Function.Periodic (fun y => G (x,y)) 1) :
    Continuous (unitPeriodicLift G hx hy) := by
  have hq : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  apply (hq.prodMap hq).continuous_comp_iff.mp
  exact hG

/-- Every continuous rectangular periodic lift used by the book is an
actual continuous test on the normalized two-torus. -/
theorem periodic_test_descends (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) (hper : PeriodicXY F Lx Ly) :
    ∃ f : C(UnitAddTorus (Fin 2),ℝ), ∀ z, f (normalizedTorusPoint Lx Ly z)=F z := by
  let G : ℝ × ℝ → ℝ := fun z => F (Lx*z.1,Ly*z.2)
  have hG : Continuous G := hF.comp
    ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd))
  have hx : ∀ y, Function.Periodic (fun x => G (x,y)) 1 := by
    intro y x
    change F (Lx*(x+1),Ly*y)=F (Lx*x,Ly*y)
    rw [mul_add,mul_one]
    exact hper.1 (Ly*y) (Lx*x)
  have hy : ∀ x, Function.Periodic (fun y => G (x,y)) 1 := by
    intro x y
    change F (Lx*x,Ly*(y+1))=F (Lx*x,Ly*y)
    rw [mul_add,mul_one]
    exact hper.2 (Lx*x) (Ly*y)
  let f : C(UnitAddTorus (Fin 2),ℝ) :=
    ⟨fun z => unitPeriodicLift G hx hy (z 0,z 1),
      (unitPeriodicLift_continuous G hG hx hy).comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩
  refine ⟨f,?_⟩
  intro z
  change unitPeriodicLift G hx hy
    (((z.1/Lx : ℝ) : UnitAddCircle),((z.2/Ly : ℝ) : UnitAddCircle))=F z
  rw [unitPeriodicLift_coe]
  dsimp [G]
  have he : (Lx*(z.1/Lx),Ly*(z.2/Ly))=z := by
    ext <;> field_simp [ne_of_gt hLx,ne_of_gt hLy]
  rw [he]

/-- Uniform approximation for the original periodic lifts, with exactly
the same real Fourier polynomials as the finite-system test spaces. -/
theorem periodic_test_real_polynomial_dense (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) (hper : PeriodicXY F Lx Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : (Fin 2 → ℤ) →₀ ℂ, ∀ z, |realFourierPolynomial Lx Ly a z-F z| < ε := by
  obtain ⟨f,hf⟩ := periodic_test_descends Lx Ly hLx hLy F hF hper
  obtain ⟨a,ha⟩ := torus_test_real_polynomial_dense Lx Ly f ε hε
  refine ⟨a,?_⟩
  intro z
  simpa only [← realFourierPolynomial_expand,hf] using ha z

namespace SmoothPeriodicScalarCurve

/-- The temporal weak-test estimate for every original continuous periodic
lift, without assuming Fourier approximation or a density limit. -/
theorem continuous_periodic_moment_time_control (g : SmoothPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : Continuous φ) (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h →
      (∫ t in Icc 0 g.T, |s.momentInterpolant φ (t+h)-s.momentInterpolant φ t|) ≤ ε+h*C := by
  obtain ⟨f,hf⟩ := periodic_test_descends _ _ g.initial.hLx g.initial.hLy φ hφ hpφ
  have he : (fun z => f (normalizedTorusPoint g.initial.Lx g.initial.Ly z))=φ := funext hf
  have hh := g.continuous_torus_moment_time_control hg R f ε hε
  rw [he] at hh
  exact hh

/-- A genuine small-time modulus for each continuous periodic test, uniform
in the actual time grid and penalty and eventually in the Fourier cutoff. -/
theorem continuous_periodic_moment_time_modulus (g : SmoothPeriodicScalarCurve)
    (hg : g.SmoothFactorTimeProfile) (R : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : Continuous φ) (hpφ : PeriodicXY φ g.initial.Lx g.initial.Ly)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      ∀ N (hN : 0 < N) κ, 0 ≤ κ → κ ≤ 1 →
      ∀ s : (g.toScalarGrid N hN).FiniteFourierTrajectory m κ,
      (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
        (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (s.c i))) ≤ R →
      ∀ h : ℝ, 0 ≤ h → h ≤ δ →
      (∫ t in Icc 0 g.T, |s.momentInterpolant φ (t+h)-s.momentInterpolant φ t|) ≤ ε := by
  obtain ⟨C,hC,hControl⟩ := g.continuous_periodic_moment_time_control hg R φ hφ hpφ (ε/2) (half_pos hε)
  let δ := ε/(2*(C+1))
  have hc : 0 < 2*(C+1) := by linarith
  have hδ : 0 < δ := div_pos hε hc
  have he : δ*(2*(C+1))=ε := div_mul_cancel₀ ε (ne_of_gt hc)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hControl] with m hm
  intro N hN κ hκ hκ1 s hpen h hh hsmall
  have hb := hm N hN κ hκ hκ1 s hpen h hh
  have hmul := mul_le_mul_of_nonneg_right hsmall hC
  nlinarith
end SmoothPeriodicScalarCurve
end
end LSV
