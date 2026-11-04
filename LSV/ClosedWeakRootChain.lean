import LSV.WeakDensityZeroSet
import LSV.FactorRootConnection
import Mathlib.Analysis.MeanInequalitiesPow

open MeasureTheory Set
open scoped Topology
namespace LSV
noncomputable section

/-- Distributional weak directional derivative, with local integrability
included so the testing identity is not a statement about nonintegrable
Bochner integrals. All compact smooth tests are used. -/
def HasWeakDirectionalDerivative (p D : (ℝ × ℝ) → ℝ) (v : ℝ × ℝ) : Prop :=
  LocallyIntegrable p volume ∧ LocallyIntegrable D volume ∧
    ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z)

theorem memLp_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun x => |f x|^r) μ) :
    MemLp f (ENNReal.ofReal r) μ := by
  apply (integrable_norm_rpow_iff hf (by simpa using hr)
    (by simp : ENNReal.ofReal r ≠ ⊤)).mp
  simpa only [ENNReal.toReal_ofReal hr.le,Real.norm_eq_abs] using hi

theorem locallyIntegrable_of_abs_rpow (f : (ℝ × ℝ) → ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hf : AEStronglyMeasurable f volume) (hi : Integrable (fun z => |f z|^r) volume) :
    LocallyIntegrable f volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact integrable_of_abs_rpow f r hr hf.restrict hi.restrict

/-- CLOSED weak chain rule. Neither zero-set vanishing, a smooth approximation,
regularized weak identities, nor strict positivity of p are premises.
The candidate-gradient r-moment is the existing dissipation/moment estimate;
the next theorem derives it directly from the exact weighted moments. -/
theorem weak_density_root_chain_closed
    (p D : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) =
      -(∫ z, p z*smoothTestDerivative v φ z))
    (r : ℝ) (hr : 1 < r) (hr2 : r < 2)
    (hGr : Integrable (fun z => |rootGradient (1/r) (p z) (D z)|^r) volume) :
    MemLp (fun z => (p z)^(1/r)) (ENNReal.ofReal r) volume ∧
      MemLp (fun z => rootGradient (1/r) (p z) (D z)) (ENNReal.ofReal r) volume ∧
      HasWeakDirectionalDerivative (fun z => (p z)^(1/r))
        (fun z => rootGradient (1/r) (p z) (D z)) v := by
  have hzero := weak_nonnegative_derivative_zero_set p D hp hD hp0 v hweak
  obtain ⟨hroot,hchain⟩ := weak_density_root_chain p D hp hD hp0 hzero v hweak r hr hr2 hGr
  have hr0 : 0 < r := by linarith
  have hRm : AEStronglyMeasurable (fun z => (p z)^(1/r)) volume :=
    (hp.aemeasurable.pow_const (1/r)).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (fun z => rootGradient (1/r) (p z) (D z)) volume :=
    ((hp.aemeasurable.pow_const (1/r-1)).aestronglyMeasurable.const_mul (1/r)).mul hD.aestronglyMeasurable
  exact ⟨memLp_of_integrable_abs_rpow _ r hr0 hRm hroot,
    memLp_of_integrable_abs_rpow _ r hr0 hGm hGr,
    locallyIntegrable_of_abs_rpow _ r hr.le hRm hroot,
    locallyIntegrable_of_abs_rpow _ r hr.le hGm hGr,hchain⟩

/-- Weighted version using exactly the book's dissipation and inverse moment
β=r/(2-r). It removes even the candidate-gradient moment from the premises.
The weight need only be positive almost everywhere, with no uniform lower
bound. This retains all admissible r in the real-factor and positive-factor
moment budgets; no endpoint or extra moment is introduced. -/
theorem weighted_dissipation_root_chain
    (p D w : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hw : ∀ᵐ z ∂volume, 0 < w z)
    (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) =
      -(∫ z, p z*smoothTestDerivative v φ z))
    (r : ℝ) (hr : 1 < r) (hr2 : r < 2)
    (hE : Integrable (fun z => w z*(D z)^2/p z) volume)
    (hM : Integrable (fun z => p z*(w z)^(-(r/(2-r)))) volume) :
    MemLp (fun z => (p z)^(1/r)) (ENNReal.ofReal r) volume ∧
      MemLp (fun z => rootGradient (1/r) (p z) (D z)) (ENNReal.ofReal r) volume ∧
      HasWeakDirectionalDerivative (fun z => (p z)^(1/r))
        (fun z => rootGradient (1/r) (p z) (D z)) v := by
  have hzero := weak_nonnegative_derivative_zero_set p D hp hD hp0 v hweak
  have hs : ∀ᵐ z ∂volume, D z = p z*(D z/p z) := by
    filter_upwards [hzero] with z hz
    exact weak_score_identity _ _ hz
  have hEi : Integrable (fun z => p z*w z*(D z/p z)^2) volume := by
    apply hE.congr
    exact Filter.Eventually.of_forall (fun z => by
      by_cases hz : p z=0
      · simp [hz]
      · field_simp
        <;> ring)
  have hsi := integrable_weighted_score_power p w (fun z => D z/p z) r
    (by linarith) hr2 hp0 hw hEi hM
  have hGr := integrable_rootGradient_power p (fun z => D z/p z) D r hr hp0 hs hsi
  exact weak_density_root_chain_closed p D hp hD hp0 v hweak r hr hr2 hGr

/-- A two-term power inequality used only to restore the known centering
field. It does not change the inverse-weight exponent. -/
theorem abs_add_rpow_bound (a b r : ℝ) (hr : 1 ≤ r) :
    |a+b|^r ≤ (2 : ℝ)^(r-1)*(|a|^r+|b|^r) := by
  have hh : (|a|+|b|)^r ≤ (2 : ℝ)^(r-1)*(|a|^r+|b|^r) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨|a|,abs_nonneg a⟩ : NNReal) (⟨|b|,abs_nonneg b⟩ : NNReal) hr
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by linarith)).trans hh

/-- Centered dissipation version used by LSV: the moment of the centering
field is precisely the term already controlled by the scalar score and K.
No uncentered Fisher energy is required and no uniform weight lower bound
is added. R can be S+m or the calibrated-density shift S+L-n. -/
theorem centered_dissipation_root_chain
    (p D w R : (ℝ × ℝ) → ℝ) (hp : Integrable p volume) (hD : Integrable D volume)
    (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z) (hw : ∀ᵐ z ∂volume, 0 < w z)
    (v : ℝ × ℝ)
    (hweak : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) =
      -(∫ z, p z*smoothTestDerivative v φ z))
    (r : ℝ) (hr : 1 < r) (hr2 : r < 2)
    (hE : Integrable (fun z => w z*(D z-R z*p z)^2/p z) volume)
    (hM : Integrable (fun z => p z*(w z)^(-(r/(2-r)))) volume)
    (hR : Integrable (fun z => p z*|R z|^r) volume) :
    MemLp (fun z => (p z)^(1/r)) (ENNReal.ofReal r) volume ∧
      MemLp (fun z => rootGradient (1/r) (p z) (D z)) (ENNReal.ofReal r) volume ∧
      HasWeakDirectionalDerivative (fun z => (p z)^(1/r))
        (fun z => rootGradient (1/r) (p z) (D z)) v := by
  have hzero := weak_nonnegative_derivative_zero_set p D hp hD hp0 v hweak
  have hs : ∀ᵐ z ∂volume, D z = p z*(D z/p z) := by
    filter_upwards [hzero] with z hz
    exact weak_score_identity _ _ hz
  have hEi : Integrable (fun z => p z*w z*(D z/p z-R z)^2) volume := by
    apply hE.congr
    filter_upwards [hzero] with z hz
    by_cases hpz : p z=0
    · simp [hpz,hz hpz]
    · field_simp
      <;> ring
  have hcent := integrable_weighted_score_power p w (fun z => D z/p z-R z) r
    (by linarith) hr2 hp0 hw hEi hM
  have hraw : Integrable (fun z => p z*|D z/p z|^r) volume := by
    apply ((hcent.add hR).const_mul ((2 : ℝ)^(r-1))).mono'
      (hp.aestronglyMeasurable.mul
        ((ae_real_div hD.aestronglyMeasurable hp.aestronglyMeasurable).norm.aemeasurable.pow_const r).aestronglyMeasurable)
    filter_upwards [hp0] with z hz
    have hh := abs_add_rpow_bound (D z/p z-R z) (R z) r hr.le
    have he : D z/p z-R z+R z = D z/p z := by ring
    rw [he] at hh
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg hz,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r),Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left hh hz]
  have hGr := integrable_rootGradient_power p (fun z => D z/p z) D r hr hp0 hs hraw
  exact weak_density_root_chain_closed p D hp hD hp0 v hweak r hr hr2 hGr

/-- Connection to the factor dissipation constructed in the preceding stage:
the weak derivative and the root derivative are both conclusions. No chain
rule, zero-set hypothesis, or smoothness of the limiting density is an input. -/
theorem factor_dissipation_root_chain_closed
    (p η : (ℝ × ℝ) → ℝ) (r : ℝ) (hr : 1 < r) (hr2 : r < 2)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hη : ∀ z, 0 < η z)
    (hweight : Integrable (fun z => p z/(η z)^2) volume)
    (hM : Integrable (fun z => p z*(η z)^(-2*(r/(2-r)))) volume)
    (hb : BddAbove (Set.range (fun φ : smoothCompactTests =>
      -2*(∫ z, p z*smoothTestDerivative (0,1) φ z)-
        (∫ z, (p z/(η z)^2)*(φ z)^2)))) :
    ∃ D : (ℝ × ℝ) → ℝ, HasWeakDirectionalDerivative p D (0,1) ∧
      MemLp (fun z => (p z)^(1/r)) (ENNReal.ofReal r) volume ∧
      MemLp (fun z => rootGradient (1/r) (p z) (D z)) (ENNReal.ofReal r) volume ∧
      HasWeakDirectionalDerivative (fun z => (p z)^(1/r))
        (fun z => rootGradient (1/r) (p z) (D z)) (0,1) := by
  obtain ⟨D,hDi,hD,-,hGr⟩ := factor_dissipation_root_candidate p η r hr hr2 hp hp0 hη hweight hM hb
  obtain ⟨hroot,hgrad,hchain⟩ := weak_density_root_chain_closed p D hp hDi hp0 (0,1) hD r hr hr2 hGr
  exact ⟨D,⟨hp.locallyIntegrable,hDi.locallyIntegrable,hD⟩,hroot,hgrad,hchain⟩
end
end LSV
