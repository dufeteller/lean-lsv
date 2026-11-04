import LSV.CalibratedWeakConnection
import LSV.ClosedWeakRootChain

open MeasureTheory Filter Set
namespace LSV
noncomputable section

/-- The abstract chain rule has no r<2 restriction once its actual r-moment
is known. This does NOT enlarge any model's moment-derived exponent range. -/
theorem weak_root_chain_from_power_moment
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z))
    (r : ℝ) (hr : 1 < r)
    (hGr : Integrable (fun z => |rootGradient (1/r) (p z) (D z)|^r) volume) :
    MemLp (fun z => (p z)^(1/r)) (ENNReal.ofReal r) volume ∧
      MemLp (fun z => rootGradient (1/r) (p z) (D z)) (ENNReal.ofReal r) volume ∧
      HasWeakDirectionalDerivative (fun z => (p z)^(1/r))
        (fun z => rootGradient (1/r) (p z) (D z)) v := by
  have hzero := weak_nonnegative_derivative_zero_set p D hp hD hp0 v hweak
  obtain ⟨hroot,hchain⟩ := weak_density_root_chain_any_exponent p D hp hD hp0 hzero v hweak r hr hGr
  have hr0 : 0 < r := by linarith
  have hRm : AEStronglyMeasurable (fun z => (p z)^(1/r)) volume :=
    (hp.aemeasurable.pow_const (1/r)).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (fun z => rootGradient (1/r) (p z) (D z)) volume :=
    ((hp.aemeasurable.pow_const (1/r-1)).aestronglyMeasurable.const_mul (1/r)).mul hD.aestronglyMeasurable
  exact ⟨memLp_of_integrable_abs_rpow _ r hr0 hRm hroot,
    memLp_of_integrable_abs_rpow _ r hr0 hGm hGr,
    locallyIntegrable_of_abs_rpow _ r hr.le hRm hroot,
    locallyIntegrable_of_abs_rpow _ r hr.le hGm hGr,hchain⟩

/-- Exact square-root Fisher identity for the candidate, including p=0.
Weakness is handled separately: the next theorem makes it the TRUE weak
root derivative. -/
theorem square_root_gradient_energy (p D : ℝ) (hp : 0 ≤ p) (hz : p=0 → D=0) :
    |rootGradient (1/2) p D|^(2 : ℝ) = (1/4 : ℝ)*(D^2/p) := by
  have hscore := weak_score_identity p D hz
  have hh := rootGradient_power_identity 2 p (D/p) D (by norm_num) hp hscore
  norm_num only [Real.rpow_two] at hh
  rw [Real.rpow_two,hh]
  by_cases hpz : p=0
  · simp [hpz,hz hpz]
  · rw [sq_abs]
    field_simp
    <;> ring

/-- A finite Fisher quotient gives the actual H1 square root, even when
p vanishes. No sqrt(p) Sobolev hypothesis or weak chain formula is an input. -/
theorem weak_square_root_from_fisher
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z))
    (hE : Integrable (fun z => (D z)^2/p z) volume) :
    MemLp (fun z => (p z)^(1/2 : ℝ)) 2 volume ∧
      MemLp (fun z => rootGradient (1/2) (p z) (D z)) 2 volume ∧
      HasWeakDirectionalDerivative (fun z => (p z)^(1/2 : ℝ))
        (fun z => rootGradient (1/2) (p z) (D z)) v ∧
      (∀ᵐ z ∂volume, 4*(rootGradient (1/2) (p z) (D z))^2=(D z)^2/p z) := by
  have hz := weak_nonnegative_derivative_zero_set p D hp hD hp0 v hweak
  have hGr : Integrable (fun z => |rootGradient (1/2) (p z) (D z)|^(2 : ℝ)) volume := by
    apply (hE.const_mul (1/4 : ℝ)).congr
    filter_upwards [hp0,hz] with z h0 hzero
    exact (square_root_gradient_energy (p z) (D z) h0 hzero).symm
  obtain ⟨hroot,hgrad,hchain⟩ := weak_root_chain_from_power_moment p D hp hD hp0 v hweak 2 (by norm_num) hGr
  refine ⟨by simpa using hroot,
    by simpa using hgrad,hchain,?_⟩
  filter_upwards [hp0,hz] with z h0 hzero
  have hh := square_root_gradient_energy (p z) (D z) h0 hzero
  rw [Real.rpow_two,sq_abs] at hh
  linarith

/-- Uncentered Fisher energy is controlled by centered energy and the
existing square moment of the shift. No inverse-density moment is needed. -/
theorem centered_to_fisher_bound (p D R : ℝ) (hp : 0 ≤ p) :
    D^2/p ≤ 2*((D-R*p)^2/p)+2*(p*R^2) := by
  by_cases hpz : p=0
  · simp [hpz]
  · have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hpz)
    have hh : D^2 ≤ 2*(D-R*p)^2+2*(R*p)^2 := by nlinarith [sq_nonneg (D-2*R*p)]
    apply (div_le_iff₀ hpp).mpr
    have he : (2*((D-R*p)^2/p)+2*(p*R^2))*p = 2*(D-R*p)^2+2*(R*p)^2 := by
      field_simp
      <;> ring
    rw [he]
    exact hh

/-- Centered Fisher data give the genuine weak square root. The shift's
square moment is a proved source term in the LSV application, not a
uniform bound on that shift. -/
theorem weak_square_root_from_centered_fisher
    (p D R : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z))
    (hE : Integrable (fun z => (D z-R z*p z)^2/p z) volume)
    (hR : Integrable (fun z => p z*(R z)^2) volume) :
    MemLp (fun z => (p z)^(1/2 : ℝ)) 2 volume ∧
      MemLp (fun z => rootGradient (1/2) (p z) (D z)) 2 volume ∧
      HasWeakDirectionalDerivative (fun z => (p z)^(1/2 : ℝ))
        (fun z => rootGradient (1/2) (p z) (D z)) v ∧
      (∀ᵐ z ∂volume, 4*(rootGradient (1/2) (p z) (D z))^2=(D z)^2/p z) := by
  have hFi : Integrable (fun z => (D z)^2/p z) volume := by
    apply ((hE.const_mul 2).add (hR.const_mul 2)).mono'
      (ae_real_div (hD.aestronglyMeasurable.pow 2) hp.aestronglyMeasurable)
    filter_upwards [hp0] with z hz
    simp only [Pi.pow_apply,Pi.mul_apply,Real.norm_eq_abs,Pi.add_apply,abs_of_nonneg (div_nonneg (sq_nonneg _) hz)]
    exact centered_to_fisher_bound (p z) (D z) (R z) hz
  exact weak_square_root_from_fisher p D hp hD hp0 v hweak hFi

/-- Centering commutes with the actual root derivative formula without
any division by p on its zero set. -/
theorem rootGradient_centering (α p D R : ℝ) (hα : 0 < α) (hp : 0 ≤ p) :
    rootGradient α p D-α*R*p^α = rootGradient α p (D-R*p) := by
  have hh := rootGradient_score α p R (p*R) hα hp rfl
  dsimp [rootGradient] at hh ⊢
  nlinarith [hh]

/-- Exact centered square-root energy for the derivative constructed above.
It is valid even at zeros of p, whose weak derivative vanishes there. -/
theorem centered_square_root_energy (p D R a : ℝ) (hp : 0 ≤ p) (hz : p=0 → D=0) :
    4*a*(rootGradient (1/2) p D-(1/2 : ℝ)*R*p^(1/2 : ℝ))^2 = a*(D-R*p)^2/p := by
  rw [rootGradient_centering (1/2) p D R (by norm_num) hp]
  have hzero : p=0 → D-R*p=0 := by intro h; simp [h,hz h]
  have hh := square_root_gradient_energy p (D-R*p) hp hzero
  rw [Real.rpow_two,sq_abs] at hh
  rw [hh]
  ring
end
end LSV
