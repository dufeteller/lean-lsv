import LSV.SelectedEntropyCoercivity

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A uniform Gaussian moment and the book's subquadratic inverse-factor
growth give the same inverse moment bound on every expanding domain.
The Gaussian estimate itself is a separate obligation of the factor equation. -/
theorem gaussian_inverse_factor_budget
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p w : ℕ → Ω → ℝ) (y : Ω → ℝ) (β γ C G : ℝ)
    (hβγ : β ≤ γ) (hC : 0 ≤ C)
    (hp : ∀ n, ∀ᵐ z ∂μ, 0 ≤ p n z)
    (hwp : ∀ n, ∀ᵐ z ∂μ, 0 ≤ w n z)
    (hw : ∀ n, ∀ᵐ z ∂μ, w n z ≤ C * Real.exp (β * (y z)^2))
    (hmw : ∀ n, AEStronglyMeasurable (fun z => p n z * w n z) μ)
    (hig : ∀ n, Integrable (fun z => p n z * Real.exp (γ * (y z)^2)) μ)
    (hgauss : ∀ n, (∫ z, p n z * Real.exp (γ * (y z)^2) ∂μ) ≤ G) :
    ∀ n, Integrable (fun z => p n z * w n z) μ ∧
      (∫ z, p n z * w n z ∂μ) ≤ C * G := by
  intro n
  have hdom : ∀ᵐ z ∂μ,
      |p n z * w n z| ≤ C * (p n z * Real.exp (γ * (y z)^2)) := by
    filter_upwards [hp n, hwp n, hw n] with z hpz hwpz hwz
    have he : β * (y z)^2 ≤ γ * (y z)^2 :=
      mul_le_mul_of_nonneg_right hβγ (sq_nonneg _)
    have hwe : w n z ≤ C * Real.exp (γ * (y z)^2) :=
      hwz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC)
    rw [abs_of_nonneg (mul_nonneg hpz hwpz)]
    nlinarith [mul_le_mul_of_nonneg_left hwe hpz]
  have hi := (hig n).const_mul C
  have hiw : Integrable (fun z => p n z * w n z) μ := hi.mono' (hmw n) hdom
  have hbound := integral_mono_ae hiw hi (hdom.mono (fun z hz => (le_abs_self _).trans hz))
  rw [integral_const_mul] at hbound
  exact ⟨hiw,hbound.trans (mul_le_mul_of_nonneg_left (hgauss n) hC)⟩

/-- The same Gaussian margin makes inverse-factor tails uniformly small.
This is the estimate needed when cutting off the factor coordinate. -/
theorem gaussian_inverse_factor_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p w : ℕ → Ω → ℝ) (y : Ω → ℝ) (β γ C G R : ℝ)
    (hβγ : β < γ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hp : ∀ n, ∀ᵐ z ∂μ, 0 ≤ p n z)
    (hwp : ∀ n, ∀ᵐ z ∂μ, 0 ≤ w n z)
    (hw : ∀ n, ∀ᵐ z ∂μ, w n z ≤ C * Real.exp (β * (y z)^2))
    (hmw : ∀ n, AEStronglyMeasurable (fun z => p n z * w n z) μ)
    (hig : ∀ n, Integrable (fun z => p n z * Real.exp (γ * (y z)^2)) μ)
    (hgauss : ∀ n, (∫ z, p n z * Real.exp (γ * (y z)^2) ∂μ) ≤ G)
    (hset : MeasurableSet {z | R < |y z|}) :
    ∀ n, (∫ z in {z | R < |y z|}, p n z * w n z ∂μ) ≤
      C * Real.exp (-(γ - β) * R^2) * G := by
  intro n
  let K := C * Real.exp (-(γ - β) * R^2)
  have hK : 0 ≤ K := mul_nonneg hC (Real.exp_pos _).le
  have hdom : ∀ᵐ z ∂μ.restrict {z | R < |y z|},
      |p n z * w n z| ≤ K * (p n z * Real.exp (γ * (y z)^2)) := by
    filter_upwards [ae_restrict_of_ae (hp n),
      ae_restrict_of_ae (hwp n),
      ae_restrict_of_ae (hw n),
      ae_restrict_mem hset] with z hpz hwpz hwz hz
    have hr2 : R^2 ≤ (y z)^2 := by
      nlinarith [sq_nonneg (y z), sq_abs (y z)]
    have he : β * (y z)^2 ≤ -(γ - β) * R^2 + γ * (y z)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hβγ.le) (sub_nonneg.mpr hr2)]
    have hexp := Real.exp_le_exp.mpr he
    rw [Real.exp_add] at hexp
    have hweight : w n z ≤ K * Real.exp (γ * (y z)^2) := by
      dsimp [K]
      nlinarith [mul_le_mul_of_nonneg_left hexp hC]
    rw [abs_of_nonneg (mul_nonneg hpz hwpz)]
    nlinarith [mul_le_mul_of_nonneg_left hweight hpz]
  have higTail : Integrable (fun z => p n z * Real.exp (γ * (y z)^2))
      (μ.restrict {z | R < |y z|}) := (hig n).mono_measure Measure.restrict_le_self
  have hiw : Integrable (fun z => p n z * w n z) (μ.restrict {z | R < |y z|}) :=
    (higTail.const_mul K).mono' ((hmw n).mono_measure Measure.restrict_le_self) hdom
  have hbound := integral_mono_ae hiw (higTail.const_mul K)
    (hdom.mono (fun z hz => (le_abs_self _).trans hz))
  rw [integral_const_mul] at hbound
  have hnonneg : 0 ≤ᵐ[μ] (fun z => p n z * Real.exp (γ * (y z)^2)) :=
    (hp n).mono (fun z hz => mul_nonneg hz (Real.exp_pos _).le)
  have hrestrict := integral_mono_measure
    (μ := μ.restrict {z | R < |y z|}) (ν := μ)
    Measure.restrict_le_self hnonneg (hig n)
  have hh := mul_le_mul_of_nonneg_left (hrestrict.trans (hgauss n)) hK
  dsimp [K] at hbound hh ⊢
  nlinarith

namespace TorusLSVData

/-- Instantiation for the smooth calibrated cells, with a Gaussian bound
whose constant can be chosen independently of the torus. -/
theorem inverseFactorMoment_le_of_gaussian (d : TorusLSVData)
    (β γ C G : ℝ) (hβγ : β ≤ γ) (hC : 0 ≤ C)
    (hweight : ∀ y ∈ Icc 0 d.Ly,
      1 / (d.eta y)^2 ≤ C * Real.exp (β * y^2))
    (hgauss : rectIntegral d.Lx d.Ly
      (fun x y => d.p (x,y) * Real.exp (γ * y^2)) ≤ G) :
    d.inverseFactorMoment ≤ C * G := by
  have hleft : Continuous (fun z : ℝ × ℝ => d.p z / (d.eta z.2)^2) :=
    d.sp.continuous.div ((d.seta.continuous.comp continuous_snd).pow 2)
      (fun z => pow_ne_zero _ (ne_of_gt (d.peta z.2)))
  have hright : Continuous (fun z : ℝ × ℝ =>
      C * (d.p z * Real.exp (γ * z.2^2))) :=
    continuous_const.mul (d.sp.continuous.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.pow 2))))
  have hb := rectIntegral_mono_on d.Lx d.Ly _ _ hleft hright (fun z hz => by
    have hw := hweight z.2 hz.2
    have he : β*z.2^2 ≤ γ*z.2^2 := mul_le_mul_of_nonneg_right hβγ (sq_nonneg _)
    have hwe : 1/(d.eta z.2)^2 ≤ C*Real.exp (γ*z.2^2) :=
      hw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC)
    change d.p z/(d.eta z.2)^2 ≤ C*(d.p z*Real.exp (γ*z.2^2))
    have hmul := mul_le_mul_of_nonneg_left hwe (d.pp z).le
    calc
      d.p z/(d.eta z.2)^2 = d.p z*(1/(d.eta z.2)^2) := by ring
      _ ≤ d.p z*(C*Real.exp (γ*z.2^2)) := hmul
      _ = C*(d.p z*Real.exp (γ*z.2^2)) := by ring)
  change d.inverseFactorMoment ≤ _ at hb
  have he : rectIntegral d.Lx d.Ly (fun x y =>
      C * (d.p (x,y) * Real.exp (γ*y^2))) =
      C * rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)*Real.exp (γ*y^2)) := by
    unfold rectIntegral
    simp_rw [integral_const_mul]
  rw [he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hgauss hC)

end TorusLSVData

/-- One moment constant now controls entropy coercivity across an arbitrary
family of growing smooth tori. The two primitive bounds below are exactly
the factor Gaussian estimate and inverse-coefficient growth to be connected
to the book's coefficient approximation. -/
theorem growing_tori_entropy_threshold_of_gaussian
    (d : ℕ → TorusLSVData) (β γ C G : ℝ)
    (hβγ : β ≤ γ) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hLy : ∀ n, 1 ≤ (d n).Ly)
    (hm : ∀ n, (∫ x in Icc 0 (d n).Lx, (d n).q x) = 1)
    (hweight : ∀ n y, y ∈ Icc 0 (d n).Ly →
      1 / ((d n).eta y)^2 ≤ C * Real.exp (β * y^2))
    (hgauss : ∀ n, rectIntegral (d n).Lx (d n).Ly
      (fun x y => (d n).p (x,y) * Real.exp (γ * y^2)) ≤ G) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ n,
      Real.log 2 ≤ (d n).conditionalEntropy →
      Real.exp (2 * (d n).conditionalEntropy) ≤ 4 * Q * (d n).dissipation := by
  let Q := C*G+1
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨Q,hQ,?_⟩
  intro n hE
  have hqn := (d n).inverseFactorMoment_le_of_gaussian β γ C G hβγ hC
    (hweight n) (hgauss n)
  have hq : (d n).inverseFactorMoment ≤ Q := by dsimp [Q]; linarith
  exact (d n).entropy_threshold_coercivity Q (hm n) (hLy n) hq hE
end
end LSV
