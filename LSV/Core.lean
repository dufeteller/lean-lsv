import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# LSV : premiers lemmes vérifiables

Ce fichier ne formule pas le théorème global d'existence.
Les intégrales sont des intégrales de Bochner réelles, sur un espace mesuré
arbitraire. Les hypothèses d'intégrabilité sont explicites.
-/

open MeasureTheory
open scoped BigOperators

namespace LSV

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Identité exacte de calibration pour le quotient régularisé. -/
theorem regularized_calibration
    (p v : Ω → ℝ) (c : ℝ)
    (hp : Integrable p μ) (hvp : Integrable (fun y => v y * p y) μ)
    (hden : c + (∫ y, v y * p y ∂μ) ≠ 0) :
    (∫ y, ((c + (∫ z, p z ∂μ) * v y) /
      (c + ∫ z, v z * p z ∂μ)) * p y ∂μ) = ∫ y, p y ∂μ := by
  let Q := ∫ y, p y ∂μ
  let R := ∫ y, v y * p y ∂μ
  change (∫ y, ((c + Q * v y) / (c + R)) * p y ∂μ) = Q
  calc
    _ = ∫ y, (c * p y + Q * (v y * p y)) / (c + R) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = (c * Q + Q * R) / (c + R) := by
      rw [integral_div, integral_add (hp.const_mul c) (hvp.const_mul Q)]
      rw [integral_const_mul, integral_const_mul]
    _ = Q := by
      apply (div_eq_iff hden).2
      ring

/-- La positivité de c et des densités donne le dénominateur non nul. -/
theorem regularized_denominator_pos
    (p v : Ω → ℝ) {c : ℝ} (hc : 0 < c)
    (hp : 0 ≤ᵐ[μ] p) (hv : 0 ≤ᵐ[μ] v) :
    0 < c + ∫ y, v y * p y ∂μ := by
  have hR : 0 ≤ ∫ y, v y * p y ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hp, hv] with y hpy hvy
    exact mul_nonneg hvy hpy
  linarith

/-- Identité sans régularisation : w = v / M. -/
theorem unregularized_calibration
    (p v : Ω → ℝ) (hR : (∫ y, v y * p y ∂μ) ≠ 0) :
    (∫ y, ((∫ z, p z ∂μ) * v y /
      (∫ z, v z * p z ∂μ)) * p y ∂μ) = ∫ y, p y ∂μ := by
  calc
    _ = ∫ y, ((∫ z, p z ∂μ) / (∫ z, v z * p z ∂μ)) * (v y * p y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = _ := by
      rw [integral_const_mul]
      exact div_mul_cancel₀ _ hR

/-- Coercivité de la forme de corrélation, sans petitesse de la variance. -/
theorem correlation_coercivity (ρ A B : ℝ) :
    (1 - |ρ|) * (A ^ 2 + B ^ 2) ≤ A ^ 2 + 2 * ρ * A * B + B ^ 2 := by
  have h1 := abs_le.mp (le_refl |ρ|)
  have hplus : 0 ≤ (|ρ| + ρ) * (A + B) ^ 2 :=
    mul_nonneg (by linarith [h1.1]) (sq_nonneg _)
  have hminus : 0 ≤ (|ρ| - ρ) * (A - B) ^ 2 :=
    mul_nonneg (by linarith [h1.2]) (sq_nonneg _)
  nlinarith

/-- Le coefficient coercif est strictement positif pour |ρ| < 1. -/
theorem coercivity_constant_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - |ρ| := by
  linarith

/-- Cauchy--Schwarz sous forme de positivité d'un polynôme quadratique. -/
theorem discriminant_nonpos (A B C : ℝ) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C) : B ^ 2 ≤ A * C := by
  by_cases hc : C = 0
  · subst C
    have hb : B = 0 := by
      by_contra hb
      have ht := h (-(A + 1) / (2 * B))
      have he : A + 2 * (-(A + 1) / (2 * B)) * B +
          (-(A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp
        <;> ring
      rw [he] at ht
      linarith
    simp [hb]
  · have hcpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hc)
    have ht := mul_nonneg (h (-B / C)) hC
    have he : (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C =
        A * C - B ^ 2 := by
      field_simp
      <;> ring
    rw [he] at ht
    linarith

/-- Cauchy--Schwarz pondérée pour de véritables intégrales, pas des sommes finies. -/
theorem weighted_cauchy_schwarz
    (w a b : Ω → ℝ) (hw : 0 ≤ᵐ[μ] w)
    (haa : Integrable (fun y => w y * a y ^ 2) μ)
    (hab : Integrable (fun y => w y * a y * b y) μ)
    (hbb : Integrable (fun y => w y * b y ^ 2) μ) :
    (∫ y, w y * a y * b y ∂μ) ^ 2 ≤
      (∫ y, w y * a y ^ 2 ∂μ) * (∫ y, w y * b y ^ 2 ∂μ) := by
  apply discriminant_nonpos
  · apply integral_nonneg_of_ae
    filter_upwards [hw] with y hy
    exact mul_nonneg hy (sq_nonneg _)
  · intro t
    have hn : 0 ≤ ∫ y, w y * (a y + t * b y) ^ 2 ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hw] with y hy
      exact mul_nonneg hy (sq_nonneg _)
    have he : (∫ y, w y * (a y + t * b y) ^ 2 ∂μ) =
        (∫ y, w y * a y ^ 2 ∂μ) +
        2 * t * (∫ y, w y * a y * b y ∂μ) +
        t ^ 2 * (∫ y, w y * b y ^ 2 ∂μ) := by
      calc
        _ = ∫ y, (w y * a y ^ 2 + (2 * t) * (w y * a y * b y)) +
            t ^ 2 * (w y * b y ^ 2) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with y
          ring
        _ = _ := by
          have hsum : Integrable (fun y => w y * a y ^ 2 +
              (2*t) * (w y * a y * b y)) μ := haa.add (hab.const_mul (2*t))
          rw [integral_add hsum (hbb.const_mul (t^2)),
            integral_add haa (hab.const_mul (2*t)), integral_const_mul,
            integral_const_mul]
    rw [he] at hn
    exact hn

end LSV
