import LSV.Core

/-!
# LSV : estimation centrée m² ≤ K D

La mesure μ représente ici la loi conditionnelle u(y) dy à x fixé.
On suppose une mesure de probabilité, ∫w = 1 et ∫f = 0.
La finitude de la dissipation pondérée et les intégrabilités intermédiaires
sont des hypothèses explicites : leur obtention par l'EDP n'est pas formalisée ici.
-/

open MeasureTheory

namespace LSV

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Identité ponctuelle utilisée pour le produit scalaire centré. -/
theorem centered_cross_identity (w f m : ℝ) (hw : w ≠ 0) :
    w * (f - m) * (w⁻¹ - 1) = f - w * f + m * (w - 1) := by
  field_simp
  <;> ring

/-- Identité ponctuelle donnant la quantité K. -/
theorem inverse_weight_identity (w : ℝ) (hw : w ≠ 0) :
    w * (w⁻¹ - 1) ^ 2 = w⁻¹ - 2 + w := by
  field_simp
  <;> ring

/-- Estimation centrée dans un espace de probabilité arbitraire. -/
theorem centered_dissipation [IsProbabilityMeasure μ]
    (w f : Ω → ℝ)
    (hwpos : ∀ᵐ y ∂μ, 0 < w y)
    (hw : Integrable w μ)
    (hiw : Integrable (fun y => (w y)⁻¹) μ)
    (hf : Integrable f μ)
    (hwf : Integrable (fun y => w y * f y) μ)
    (hwone : (∫ y, w y ∂μ) = 1)
    (hfzero : (∫ y, f y ∂μ) = 0)
    (hD : Integrable (fun y => w y * (f y - ∫ z, w z * f z ∂μ) ^ 2) μ) :
    (∫ y, w y * f y ∂μ) ^ 2 ≤
      ((∫ y, (w y)⁻¹ ∂μ) - 1) *
      (∫ y, w y * (f y - ∫ z, w z * f z ∂μ) ^ 2 ∂μ) := by
  let m := ∫ y, w y * f y ∂μ
  let a : Ω → ℝ := fun y => f y - m
  let b : Ω → ℝ := fun y => (w y)⁻¹ - 1
  have hone : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have htwo : Integrable (fun _ : Ω => (2 : ℝ)) μ := integrable_const 2
  have hcross : (fun y => w y * a y * b y) =ᵐ[μ]
      (fun y => f y - w y * f y + m * (w y - 1)) := by
    filter_upwards [hwpos] with y hy
    exact centered_cross_identity (w y) (f y) m (ne_of_gt hy)
  have hsquare : (fun y => w y * b y ^ 2) =ᵐ[μ]
      (fun y => (w y)⁻¹ - 2 + w y) := by
    filter_upwards [hwpos] with y hy
    exact inverse_weight_identity (w y) (ne_of_gt hy)
  have hab : Integrable (fun y => w y * a y * b y) μ :=
    ((hf.sub hwf).add ((hw.sub hone).const_mul m)).congr hcross.symm
  have hbb : Integrable (fun y => w y * b y ^ 2) μ :=
    ((hiw.sub htwo).add hw).congr hsquare.symm
  have hcrossval : (∫ y, w y * a y * b y ∂μ) = -m := by
    rw [integral_congr_ae hcross]
    have hdiff : Integrable (fun y => f y - w y * f y) μ := hf.sub hwf
    have hwsub : Integrable (fun y => w y - 1) μ := hw.sub hone
    rw [integral_add hdiff (hwsub.const_mul m),
      integral_sub hf hwf, integral_const_mul, integral_sub hw hone]
    simp [hwone, hfzero, m]
  have hsquareval : (∫ y, w y * b y ^ 2 ∂μ) = (∫ y, (w y)⁻¹ ∂μ) - 1 := by
    rw [integral_congr_ae hsquare]
    have hdiff : Integrable (fun y => (w y)⁻¹ - 2) μ := hiw.sub htwo
    rw [integral_add hdiff hw, integral_sub hiw htwo]
    simp [hwone]
    <;> ring
  have hnonneg : 0 ≤ᵐ[μ] w := hwpos.mono (fun _ hy => le_of_lt hy)
  have hcs := weighted_cauchy_schwarz w a b hnonneg hD hab hbb
  rw [hcrossval, hsquareval] at hcs
  simpa [a, m, mul_comm] using hcs

end LSV
