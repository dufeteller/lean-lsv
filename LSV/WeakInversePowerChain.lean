import LSV.ScalarPowerTruncation
import LSV.LpFunctionalDualPower

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- The inverse root gradient uses precisely the original exponent r:
u^(r-1) belongs to its Holder conjugate, so no additional power is needed. -/
theorem inverse_power_gradient_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u D : Ω→ℝ) (r : ℝ) (hr : 1<r)
    (hu : MemLp u (ENNReal.ofReal r) μ) (hD : MemLp D (ENNReal.ofReal r) μ)
    (hu0 : ∀ᵐ z ∂μ,0≤u z) :
    Integrable (fun z=>(u z)^r) μ ∧
    Integrable (fun z=>r*(u z)^(r-1)*D z) μ := by
  have hrs:=Real.HolderConjugate.conjExponent hr
  have hui : Integrable (fun z=>|u z|^r) μ := by
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal (by linarith : 0≤r)] using
      hu.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith : 0<r)).ne' ENNReal.ofReal_ne_top
  have hpow : Integrable (fun z=>(u z)^r) μ := hui.congr
    (hu0.mono (fun z hz=>by simpa only [abs_of_nonneg hz]))
  have hq : MemLp (fun z=>(u z)^(r-1)) (ENNReal.ofReal (Real.conjExponent r)) μ := by
    apply memLp_of_integrable_abs_rpow _ _ hrs.symm.pos
      (hu.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
    apply hpow.congr
    filter_upwards [hu0] with z hz
    rw [abs_of_nonneg (Real.rpow_nonneg hz _),←Real.rpow_mul hz,hrs.sub_one_mul_conj]
  letI : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent r)) (ENNReal.ofReal r):=
    hrs.symm.ennrealOfReal
  have hi : Integrable (fun z=>(u z)^(r-1)*D z) μ:=memLp_one_iff_integrable.mp (hq.fun_mul hD)
  exact ⟨hpow,by simpa only [mul_assoc] using hi.const_mul r⟩

/-- Young's inequality gives a quantitative L1 estimate at the same r,
without an extra power of the root or its derivative. -/
theorem inverse_power_gradient_pointwise_bound (u D r : ℝ) (hr : 1<r) (hu : 0≤u) :
    |r*u^(r-1)*D|≤(r-1)*u^r+|D|^r := by
  have hrs:=Real.HolderConjugate.conjExponent hr
  have hy:=Real.young_inequality_of_nonneg (Real.rpow_nonneg hu (r-1)) (abs_nonneg D) hrs.symm
  rw [←Real.rpow_mul hu,hrs.sub_one_mul_conj] at hy
  have hh:=mul_le_mul_of_nonneg_left hy (by linarith : 0≤r)
  have he : r*(u^r/Real.conjExponent r+|D|^r/r)=(r-1)*u^r+|D|^r := by
    unfold Real.conjExponent
    field_simp
    <;> ring
  rw [he] at hh
  simpa only [abs_mul,abs_of_pos (by linarith : 0<r),
    abs_of_nonneg (Real.rpow_nonneg hu (r-1)),mul_assoc] using hh

theorem inverse_power_gradient_L1_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u D : Ω→ℝ) (r : ℝ) (hr : 1<r)
    (hu : MemLp u (ENNReal.ofReal r) μ) (hD : MemLp D (ENNReal.ofReal r) μ)
    (hu0 : ∀ᵐ z ∂μ,0≤u z) :
    (∫ z,|r*(u z)^(r-1)*D z| ∂μ)≤
      (r-1)*(∫ z,(u z)^r ∂μ)+(∫ z,|D z|^r ∂μ) := by
  obtain ⟨hpi,hDi⟩:=inverse_power_gradient_integrable μ u D r hr hu hD hu0
  have hDp : Integrable (fun z=>|D z|^r) μ:=by
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal (by linarith : 0≤r)] using
      hD.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith : 0<r)).ne' ENNReal.ofReal_ne_top
  have hb:=integral_mono_ae hDi.abs ((hpi.const_mul (r-1)).add hDp)
    (hu0.mono (fun z hz=>inverse_power_gradient_pointwise_bound (u z) (D z) r hr hz))
  simpa only [Pi.add_apply,integral_add (hpi.const_mul (r-1)) hDp,integral_const_mul] using hb

/-- The inverse weak chain rule. A nonnegative weak W1,r field has its
r-th power in W1,1 with the actual derivative r*u^(r-1)*D. The proof first
uses bounded C1 truncations and then dominated convergence. -/
theorem weak_inverse_power_chain
    (u D : (ℝ×ℝ)→ℝ) (r : ℝ) (hr : 1<r)
    (hu : MemLp u (ENNReal.ofReal r) volume) (hD : MemLp D (ENNReal.ofReal r) volume)
    (hu0 : ∀ᵐ z ∂volume,0≤u z) (v : ℝ×ℝ)
    (hw : HasWeakDirectionalDerivative u D v) :
    Integrable (fun z=>(u z)^r) volume ∧
    Integrable (fun z=>r*(u z)^(r-1)*D z) volume ∧
    HasWeakDirectionalDerivative (fun z=>(u z)^r) (fun z=>r*(u z)^(r-1)*D z) v := by
  obtain ⟨hpi,hGi⟩:=inverse_power_gradient_integrable volume u D r hr hu hD hu0
  refine ⟨hpi,hGi,hpi.locallyIntegrable,hGi.locallyIntegrable,?_⟩
  intro φ
  let F (n : ℕ):=scalarPowerCut r (n:ℝ)
  let F' (n : ℕ):=scalarPowerCutDerivative r (n:ℝ)
  have hc (n : ℕ):Continuous (F n):=continuous_iff_continuousAt.mpr
    (fun x=>(scalarPowerCut_hasDerivAt r (n:ℝ) hr x).continuousAt)
  have hc' (n : ℕ):Continuous (F' n):=scalarPowerCutDerivative_continuous r (n:ℝ) hr
  have hweak (n : ℕ):HasWeakDirectionalDerivative (fun z=>F n (u z))
      (fun z=>F' n (u z)*D z) v:=local_weak_scalar_composition u D v hw
    (F n) (F' n) (scalarPowerCut_hasDerivAt r (n:ℝ) hr) (hc' n)
    (r*(n:ℝ)^(r-1)) (mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (scalarPowerCutDerivative_bound r (n:ℝ) hr (Nat.cast_nonneg n))
  have hevent (z : ℝ×ℝ):∀ᶠ n : ℕ in atTop,u z≤(n:ℝ):=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (u z))
  have h1:=tendsto_integral_of_dominated_convergence
    (F:=fun n z=>F' n (u z)*D z*φ z) (f:=fun z=>r*(u z)^(r-1)*D z*φ z)
    (fun z=>|r*(u z)^(r-1)*D z*φ z|)
    (fun n=>((hc' n).comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
      hD.aestronglyMeasurable |>.mul φ.property.1.continuous.aestronglyMeasurable)
    (smooth_test_value_integrable volume _ hGi φ).abs
    (fun n=>hu0.mono (fun z hz=>by
      simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg (φ z))
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg (D z))
      rw [abs_of_nonneg (scalarPowerCutDerivative_nonneg r (n:ℝ) (u z) hr),
        abs_of_pos (by linarith : 0<r),abs_of_nonneg (Real.rpow_nonneg hz _)]
      exact scalarPowerCutDerivative_le_power r (n:ℝ) (u z) hr hz))
    (hu0.mono (fun z hz=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [hevent z] with n hn
      dsimp only [F',Pi.mul_apply]
      rw [scalarPowerCutDerivative_eq r (n:ℝ) (u z) hz hn]))
  have hdivs : ContDiff ℝ ∞ (smoothTestDerivative v φ):=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hdivc:Continuous (smoothTestDerivative v φ):=hdivs.continuous
  have h2:=tendsto_integral_of_dominated_convergence
    (F:=fun n z=>F n (u z)*smoothTestDerivative v φ z)
    (f:=fun z=>(u z)^r*smoothTestDerivative v φ z)
    (fun z=>|(u z)^r*smoothTestDerivative v φ z|)
    (fun n=>((hc n).comp_aestronglyMeasurable hu.aestronglyMeasurable).mul hdivc.aestronglyMeasurable)
    (smooth_test_derivative_integrable volume _ hpi v φ).abs
    (fun n=>hu0.mono (fun z hz=>by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,
        abs_of_nonneg (scalarPowerCut_nonneg_le r (n:ℝ) (u z) hr hz).1,
        abs_of_nonneg (Real.rpow_nonneg hz _)]
      exact mul_le_mul_of_nonneg_right (scalarPowerCut_nonneg_le r (n:ℝ) (u z) hr hz).2
        (abs_nonneg _)))
    (hu0.mono (fun z hz=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [hevent z] with n hn
      dsimp only [F]
      rw [scalarPowerCut_eq r (n:ℝ) (u z) hr hz hn]))
  have he (n : ℕ): (∫ z,F' n (u z)*D z*φ z)=
      -(∫ z,F n (u z)*smoothTestDerivative v φ z):=(hweak n).2.2 φ
  exact tendsto_nhds_unique h1 ((h2.neg).congr' (Eventually.of_forall (fun n=>(he n).symm)))

end
end LSV
