import LSV.LpWeakDerivativeRepresentation

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Strong L1 convergence passes every bounded measurable pairing. -/
theorem integral_bounded_multiplier_tendsto
    (u : ℕ → Ω → ℝ) (p : Ω → ℝ)
    (hu : ∀ n, Integrable (u n) μ) (hp : Integrable p μ)
    (hs : Tendsto (fun n => ∫ z, |u n z-p z| ∂μ) atTop (𝓝 0))
    (f : Ω → ℝ) (hfm : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hfb : ∀ z, |f z| ≤ C) :
    Tendsto (fun n => ∫ z, u n z*f z ∂μ) atTop (𝓝 (∫ z, p z*f z ∂μ)) := by
  have hi (n : ℕ) : Integrable (fun z=>u n z*f z) μ :=
    (hu n).mul_bdd hfm.aestronglyMeasurable (ae_of_all _ (fun z=>by
      simpa only [Real.norm_eq_abs] using hfb z))
  have hpi : Integrable (fun z=>p z*f z) μ :=
    hp.mul_bdd hfm.aestronglyMeasurable (ae_of_all _ (fun z=>by
      simpa only [Real.norm_eq_abs] using hfb z))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n=>norm_nonneg _) (fun n=>?_) (by simpa only [mul_zero] using hs.const_mul C)
  rw [←integral_sub (hi n) hpi]
  calc
    ‖∫ z, u n z*f z-p z*f z ∂μ‖ ≤ ∫ z, ‖u n z*f z-p z*f z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C*|u n z-p z| ∂μ := by
      apply integral_mono ((hi n).sub hpi).norm (((hu n).sub hp).abs.const_mul C)
      intro z
      change ‖u n z*f z-p z*f z‖ ≤ C*|u n z-p z|
      rw [←sub_mul,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hfb z) (abs_nonneg _)).trans_eq (mul_comm _ _)
    _ = C*(∫ z, |u n z-p z| ∂μ) := integral_const_mul _ _

/-- Exact finite-exponent closure of weak derivatives under strong L1
convergence on a finite local cylinder. The derivatives of the limit are
constructed, not supplied. The approximating integration by parts identities
may hold only eventually for each test, as for expanding centred cells. -/
theorem lp_weak_derivative_of_strong_limit [IsFiniteMeasure μ]
    {T : Type*} [AddCommGroup T] [Module ℝ T]
    (r s : ℝ) (hrs : r.HolderConjugate s)
    (u : ℕ → Ω → ℝ) (p : Ω → ℝ) (g : ℕ → Ω → ℝ)
    (hu : ∀ n, Integrable (u n) μ) (hp : Integrable p μ)
    (hs : Tendsto (fun n => ∫ z, |u n z-p z| ∂μ) atTop (𝓝 0))
    (test div : T →ₗ[ℝ] (Ω → ℝ))
    (htm : ∀ t, Measurable (test t))
    (htb : ∀ t, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |test t z| ≤ C)
    (hdm : ∀ t, Measurable (div t))
    (hdb : ∀ t, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |div t z| ≤ C)
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal r) μ)
    (E : ℝ) (hE : 0 ≤ E)
    (hgi : ∀ n, (∫ z, |g n z|^r ∂μ) ≤ E)
    (hibp : ∀ t, ∀ᶠ n in atTop,
      (∫ z, g n z*test t z ∂μ) = -(∫ z, u n z*div t z ∂μ)) :
    ∃ D : Ω → ℝ, Measurable D ∧ Integrable D μ ∧
      MemLp D (ENNReal.ofReal r) μ ∧
      Integrable (fun z => |D z|^r) μ ∧ (∫ z, |D z|^r ∂μ) ≤ E ∧
      ∀ t, (∫ z, D z*test t z ∂μ) = -(∫ z, p z*div t z ∂μ) := by
  letI : Fact (1 ≤ ENNReal.ofReal s) := ⟨by
    simpa only [←ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hrs.symm.lt.le⟩
  have hm (t : T) : MemLp (test t) (ENNReal.ofReal s) μ := by
    obtain ⟨C,hC,hb⟩ := htb t
    exact MemLp.of_bound (htm t).aestronglyMeasurable C (ae_of_all _ (fun z=>by
      simpa only [Real.norm_eq_abs] using hb z))
  have hi (t : T) : Integrable (fun z=>p z*div t z) μ := by
    obtain ⟨C,hC,hb⟩ := hdb t
    exact hp.mul_bdd (hdm t).aestronglyMeasurable (ae_of_all _ (fun z=>by
      simpa only [Real.norm_eq_abs] using hb z))
  have hn (t : T) : ‖(hm t).toLp (test t)‖ = (∫ z, |test t z|^s ∂μ)^(1/s) := by
    rw [Lp.norm_toLp,MemLp.eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_pos.mpr hrs.symm.pos).ne' ENNReal.ofReal_ne_top (hm t),
      ENNReal.toReal_ofReal hrs.symm.nonneg]
    simp only [Real.norm_eq_abs]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg (fun z=>Real.rpow_nonneg (abs_nonneg _) _)) _)]
    simp only [one_div]
  have happrox (n : ℕ) (t : T) : |∫ z,g n z*test t z ∂μ| ≤
      E^(1/r)*‖(hm t).toLp (test t)‖ := by
    calc
      |∫ z,g n z*test t z ∂μ| ≤ ∫ z,‖g n z‖*‖test t z‖ ∂μ := by
        simpa only [Real.norm_eq_abs,abs_mul] using norm_integral_le_integral_norm (fun z=>g n z*test t z)
      _ ≤ (∫ z,‖g n z‖^r ∂μ)^(1/r)*(∫ z,‖test t z‖^s ∂μ)^(1/s) :=
        integral_mul_norm_le_Lp_mul_Lq hrs (hg n) (hm t)
      _ ≤ E^(1/r)*‖(hm t).toLp (test t)‖ := by
        simp only [Real.norm_eq_abs]
        rw [hn t]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (integral_nonneg (fun z=>Real.rpow_nonneg (abs_nonneg _) _))
            (hgi n) (one_div_nonneg.mpr hrs.nonneg))
          (Real.rpow_nonneg (integral_nonneg (fun z=>Real.rpow_nonneg (abs_nonneg _) _)) _)
  have hb (t : T) : |∫ z,p z*div t z ∂μ| ≤ E^(1/r)*‖(hm t).toLp (test t)‖ := by
    obtain ⟨C,hC,hb⟩ := hdb t
    have ht := integral_bounded_multiplier_tendsto u p hu hp hs (div t) (hdm t) C hC hb
    apply le_of_tendsto ht.abs
    filter_upwards [hibp t] with n he
    have hh := happrox n t
    rw [he,abs_neg] at hh
    exact hh
  obtain ⟨D,hDm,hD,hDr,hDri,hDb,hDweak⟩ := lp_weak_derivative_of_test_bound r s hrs p test div
    htm htb hm hi (E^(1/r)) (Real.rpow_nonneg hE _) hb
  refine ⟨D,hDm,hD,hDr,hDri,?_,hDweak⟩
  have he : (E^(1/r))^r=E := by
    rw [←Real.rpow_mul hE,one_div_mul_cancel hrs.ne_zero,Real.rpow_one]
  simpa only [he] using hDb

end
end LSV
