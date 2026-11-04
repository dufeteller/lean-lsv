import LSV.FiniteRankDensityTime

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem densityTestPairing_finset_sum {ι : Type*} (Lx Ly : ℝ) (p : ℝ × ℝ → ℝ)
    (hp : Continuous p) (I : Finset ι) (φ : ι → ℝ × ℝ → ℝ) (hφ : ∀ i, Continuous (φ i)) :
    densityTestPairing Lx Ly p (fun z => ∑ i ∈ I, φ i z)=
      ∑ i ∈ I, densityTestPairing Lx Ly p (φ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [densityTestPairing,rectIntegral]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [densityTestPairing_add Lx Ly p (φ i) (fun z => ∑ j ∈ I, φ j z)
      hp (hφ i) (continuous_finsetSum I (fun j _ => hφ j)),ih]

theorem realFourierPhase_sub (Lx Ly : ℝ) (nx ny : ℤ) (z u : ℝ × ℝ) :
    realFourierPhase Lx Ly nx ny (z.1-u.1,z.2-u.2)=
      realFourierPhase Lx Ly nx ny z-realFourierPhase Lx Ly nx ny u := by
  unfold realFourierPhase
  ring

def fourierFilterTests (Lx Ly : ℝ) (i : (Fin 2 → ℤ) × Bool) : ℝ × ℝ → ℝ :=
  realFourierMode Lx Ly (i.1 0) (i.1 1) i.2

def fourierFilterOutputs (Lx Ly : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ)
    (i : (Fin 2 → ℤ) × Bool) (z : ℝ × ℝ) : ℝ :=
  if i.2 then
    (a i.1).re*realFourierMode Lx Ly (i.1 0) (i.1 1) true z+
      (a i.1).im*realFourierMode Lx Ly (i.1 0) (i.1 1) false z
  else
    (a i.1).re*realFourierMode Lx Ly (i.1 0) (i.1 1) false z-
      (a i.1).im*realFourierMode Lx Ly (i.1 0) (i.1 1) true z

theorem fourierFilterTests_continuous (Lx Ly : ℝ) (i : (Fin 2 → ℤ) × Bool) :
    Continuous (fourierFilterTests Lx Ly i) := (realFourierMode_smooth _ _ _ _ _).continuous

theorem fourierFilterTests_periodic (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (i : (Fin 2 → ℤ) × Bool) : PeriodicXY (fourierFilterTests Lx Ly i) Lx Ly := by
  rcases i with ⟨n,b⟩
  cases b with
  | false => exact realFourier_cos_periodic Lx Ly hLx hLy (n 0) (n 1)
  | true => exact realFourier_sin_periodic Lx Ly hLx hLy (n 0) (n 1)

theorem fourierFilterOutputs_continuous (Lx Ly : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ)
    (i : (Fin 2 → ℤ) × Bool) : Continuous (fourierFilterOutputs Lx Ly a i) := by
  unfold fourierFilterOutputs
  split
  · exact (continuous_const.mul (realFourierMode_smooth _ _ _ _ _).continuous).add
      (continuous_const.mul (realFourierMode_smooth _ _ _ _ _).continuous)
  · exact (continuous_const.mul (realFourierMode_smooth _ _ _ _ _).continuous).sub
      (continuous_const.mul (realFourierMode_smooth _ _ _ _ _).continuous)

/-- A translated Fourier kernel really has this finite separated form.
This supplies the link from convolution to the actual density moments. -/
theorem realFourierPolynomial_shift_separated (Lx Ly : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ)
    (z u : ℝ × ℝ) :
    realFourierPolynomial Lx Ly a (z.1-u.1,z.2-u.2)=
      ∑ i ∈ a.support.product (Finset.univ : Finset Bool),
        fourierFilterOutputs Lx Ly a i z*fourierFilterTests Lx Ly i u := by
  rw [realFourierPolynomial_expand,Finset.product_eq_sprod,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro n _
  rw [Fintype.sum_bool]
  simp only [fourierFilterOutputs,fourierFilterTests,realFourierMode,ite_true,
    Bool.false_eq_true,ite_false,realFourierPhase_sub,Real.cos_sub,Real.sin_sub]
  ring

/-- Periodic convolution with an actual Fourier polynomial, integrating
against unnormalised rectangular Lebesgue measure. Any kernel normalization
belongs in its coefficients and is never silently inserted here. -/
def fourierSpatialFilter (Lx Ly : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ)
    (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  densityTestPairing Lx Ly p (fun u => realFourierPolynomial Lx Ly a (z.1-u.1,z.2-u.2))

theorem fourierSpatialFilter_finiteRank (Lx Ly : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ)
    (p : ℝ × ℝ → ℝ) (hp : Continuous p) (z : ℝ × ℝ) :
    fourierSpatialFilter Lx Ly a p z=
      finiteRankDensity Lx Ly (a.support.product (Finset.univ : Finset Bool))
        (fourierFilterTests Lx Ly) (fourierFilterOutputs Lx Ly a) p z := by
  unfold fourierSpatialFilter
  simp_rw [realFourierPolynomial_shift_separated]
  rw [densityTestPairing_finset_sum Lx Ly p hp
    (a.support.product (Finset.univ : Finset Bool))
    (fun i u => fourierFilterOutputs Lx Ly a i z*fourierFilterTests Lx Ly i u)
    (fun i => continuous_const.mul (fourierFilterTests_continuous Lx Ly i))]
  unfold finiteRankDensity
  apply Finset.sum_congr rfl
  intro i _
  exact densityTestPairing_const_mul Lx Ly (fourierFilterOutputs Lx Ly a i z) p _
end
end LSV
