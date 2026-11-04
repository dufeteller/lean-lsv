import LSV.FiniteMomentUniformApproximation

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false

namespace LSV
noncomputable section

theorem normalizedTorusPoint_continuous (Lx Ly : ℝ) : Continuous (normalizedTorusPoint Lx Ly) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_fst.div_const Lx)
  · exact (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_snd.div_const Ly)

def realFourierPolynomial (Lx Ly : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ) (z : ℝ × ℝ) : ℝ :=
  ∑ i ∈ a.support.product (Finset.univ : Finset Bool),
    (if i.2 then -(a i.1).im else (a i.1).re)*realFourierMode Lx Ly (i.1 0) (i.1 1) i.2 z

theorem realFourierPolynomial_expand (Lx Ly : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ) (z : ℝ × ℝ) :
    realFourierPolynomial Lx Ly a z=
      ∑ n ∈ a.support, ((a n).re*realFourierMode Lx Ly (n 0) (n 1) false z-
        (a n).im*realFourierMode Lx Ly (n 0) (n 1) true z) := by
  unfold realFourierPolynomial
  rw [Finset.product_eq_sprod,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro n _
  rw [Fintype.sum_bool]
  simp only [ite_true,Bool.false_eq_true,ite_false]
  ring

theorem realFourierPolynomial_smooth (Lx Ly : ℝ) (a : (Fin 2 → ℤ) →₀ ℂ) :
    ContDiff ℝ ∞ (realFourierPolynomial Lx Ly a) := by
  unfold realFourierPolynomial
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (realFourierMode_smooth Lx Ly (i.1 0) (i.1 1) i.2)

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- Uniform approximation of tests transfers time-translation bounds on a
finite time interval with the exact probability-mass error 2 delta T. -/
theorem momentInterpolant_time_approximation (s : g.FiniteFourierTrajectory m κ)
    (φ ψ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (δ T h C : ℝ) (hT : 0 ≤ T) (hh : 0 ≤ h)
    (happrox : ∀ z ∈ fundamentalRectangle g.initial.Lx g.initial.Ly, |φ z-ψ z| ≤ δ)
    (hψtime : (∫ t, |s.momentInterpolant ψ (t+h)-s.momentInterpolant ψ t|) ≤ h*C) :
    (∫ t in Icc 0 T, |s.momentInterpolant φ (t+h)-s.momentInterpolant φ t|) ≤ 2*δ*T+h*C := by
  have hfi := (s.momentInterpolant_time_translation φ h hh).1.abs
  have hpi := (s.momentInterpolant_time_translation ψ h hh).1.abs
  have hconst : Integrable (fun _ : ℝ => 2*δ) (volume.restrict (Icc 0 T)) := integrable_const _
  have hb (t : ℝ) : |s.momentInterpolant φ (t+h)-s.momentInterpolant φ t| ≤
      |s.momentInterpolant ψ (t+h)-s.momentInterpolant ψ t|+2*δ := by
    have h1 := s.momentInterpolant_uniform_approximation φ ψ hφ hψ δ happrox (t+h)
    have h2 := s.momentInterpolant_uniform_approximation φ ψ hφ hψ δ happrox t
    have ht1 := abs_sub_le (s.momentInterpolant φ (t+h)) (s.momentInterpolant ψ (t+h))
      (s.momentInterpolant φ t)
    have ht2 := abs_sub_le (s.momentInterpolant ψ (t+h)) (s.momentInterpolant ψ t)
      (s.momentInterpolant φ t)
    rw [abs_sub_comm (s.momentInterpolant ψ t) (s.momentInterpolant φ t)] at ht2
    linarith
  have hi := integral_mono (hfi.restrict (s := Icc 0 T))
    ((hpi.restrict (s := Icc 0 T)).add hconst) hb
  change (∫ t in Icc 0 T, |s.momentInterpolant φ (t+h)-s.momentInterpolant φ t|) ≤
    (∫ t in Icc 0 T, (|s.momentInterpolant ψ (t+h)-s.momentInterpolant ψ t|+2*δ)) at hi
  rw [integral_add (hpi.restrict (s := Icc 0 T)) hconst] at hi
  have hc : (∫ _ in Icc 0 T, (2*δ : ℝ))=T*(2*δ) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
  rw [hc] at hi
  have hp := (setIntegral_le_integral (s := Icc 0 T) hpi (ae_of_all _ (fun _ => abs_nonneg _))).trans hψtime
  linarith
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
