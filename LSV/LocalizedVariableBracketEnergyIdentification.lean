import LSV.LocalizedVariableBracketFiniteEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Finite energy in the constructed weighted measure is the actual
integrability of F²θ on time and sample space, also for unbounded F. -/
theorem bracketEnergy_memLp_integrable_square
    (d : OriginalLSVCoefficientValues) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (θ F : ℝ→Ω→ℝ)
    (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hθn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hF : MemLp (fun w:Ω×ℝ=>F w.2 w.1) 2 (d.bracketEnergyMeasure μ θ)) :
    Integrable (fun w:Ω×ℝ=>(F w.2 w.1)^2*θ w.2 w.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) := by
  have hm:Measurable (fun w:Ω×ℝ=>ENNReal.ofReal (θ w.2 w.1)):=
    (hθm.comp measurable_swap).ennreal_ofReal
  have hi:Integrable (fun w:Ω×ℝ=>(ENNReal.ofReal (θ w.2 w.1)).toReal • (F w.2 w.1)^2)
      (μ.prod (volume.restrict (Ioc 0 d.T))):=
    (integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))).mp
      hF.integrable_sq
  apply hi.congr
  filter_upwards [hθn] with w hw
  simp only [ENNReal.toReal_ofReal hw,smul_eq_mul,mul_comm]

/-- Identify the Hilbert energy with the actual time-law integral for every
finite-energy measurable integrand, without a pointwise boundedness premise. -/
theorem bracketEnergyMeasure_square_integral_of_memLp
    (d : OriginalLSVCoefficientValues) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (θ F : ℝ→Ω→ℝ)
    (hθm : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hn : ∀ᵐw∂μ.prod (volume.restrict (Ioc 0 d.T)),0≤θ w.2 w.1)
    (hF : MemLp (fun w:Ω×ℝ=>F w.2 w.1) 2 (d.bracketEnergyMeasure μ θ)) :
    (∫w, (F w.2 w.1)^2 ∂d.bracketEnergyMeasure μ θ) =
      ∫ω, (∫s in Ioc 0 d.T, (F s ω)^2*θ s ω) ∂μ := by
  have hi := d.bracketEnergy_memLp_integrable_square μ θ F hθm hn hF
  unfold bracketEnergyMeasure
  have hm : Measurable (fun w:Ω×ℝ=>ENNReal.ofReal (θ w.2 w.1)) :=
    (hθm.comp measurable_swap).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  calc
    _ = ∫w, (F w.2 w.1)^2*θ w.2 w.1 ∂μ.prod (volume.restrict (Ioc 0 d.T)) := by
      apply integral_congr_ae
      filter_upwards [hn] with w hw
      simp only [ENNReal.toReal_ofReal hw,smul_eq_mul,mul_comm]
    _ = _ := integral_prod _ hi

end OriginalLSVCoefficientValues

/-- The genuine cumulative energies of the explicit clips converge in L1.
This uses only integrability of F²θ, not boundedness of F or θ. -/
theorem clip_weighted_primitive_square_L1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν] (F θ : ℝ→Ω→ℝ)
    (hF : Measurable (fun w:ℝ×Ω=>F w.1 w.2))
    (hθ : Measurable (fun w:ℝ×Ω=>θ w.1 w.2))
    (hi : Integrable (fun w:Ω×ℝ=>(F w.2 w.1)^2*θ w.2 w.1) (μ.prod ν)) :
    Tendsto (fun n:ℕ=>∫ω,|(∫s,(clip (n+1:ℝ) (F s ω))^2*θ s ω ∂ν)-
      (∫s,(F s ω)^2*θ s ω ∂ν)| ∂μ) atTop (𝓝 0) := by
  let E:=fun n:ℕ=>fun w:Ω×ℝ=>|((clip (n+1:ℝ) (F w.2 w.1))^2-(F w.2 w.1)^2)*θ w.2 w.1|
  have hc (n:ℕ) (w:Ω×ℝ) : (clip (n+1:ℝ) (F w.2 w.1))^2≤(F w.2 w.1)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (clip_abs_le_self (n+1:ℝ) (F w.2 w.1) (by positivity)) 2
  have hdom (n:ℕ) (w:Ω×ℝ) : ‖E n w‖≤|(F w.2 w.1)^2*θ w.2 w.1| := by
    change |(|((clip (n+1:ℝ) (F w.2 w.1))^2-(F w.2 w.1)^2)*θ w.2 w.1|)|≤_
    rw [abs_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (F w.2 w.1))]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.mpr (hc n w))]
    linarith [sq_nonneg (clip (n+1:ℝ) (F w.2 w.1))]
  have hEm n : Measurable (E n):=by
    have hm:Measurable (fun w:Ω×ℝ=>((clip (n+1:ℝ) (F w.2 w.1))^2-(F w.2 w.1)^2)*θ w.2 w.1):=
      (((((continuous_clip (n+1:ℝ)).measurable.comp (hF.comp measurable_swap))).pow_const 2).sub
        ((hF.comp measurable_swap).pow_const 2)).mul (hθ.comp measurable_swap)
    exact hm.norm
  have hEi n : Integrable (E n) (μ.prod ν):=hi.abs.mono' (hEm n).aestronglyMeasurable
    (ae_of_all _ (hdom n))
  have hclipi (n:ℕ) : Integrable (fun w:Ω×ℝ=>(clip (n+1:ℝ) (F w.2 w.1))^2*θ w.2 w.1) (μ.prod ν) := by
    have hcm:Measurable (fun w:Ω×ℝ=>clip (n+1:ℝ) (F w.2 w.1)):=
      (continuous_clip (n+1:ℝ)).measurable.comp (hF.comp measurable_swap)
    have hm:Measurable (fun w:Ω×ℝ=>(clip (n+1:ℝ) (F w.2 w.1))^2*θ w.2 w.1):=
      (hcm.pow_const 2).mul (hθ.comp measurable_swap)
    apply hi.abs.mono' hm.aestronglyMeasurable
    refine ae_of_all _ (fun w=>?_)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (clip (n+1:ℝ) (F w.2 w.1))),
      abs_of_nonneg (sq_nonneg (F w.2 w.1))]
    exact mul_le_mul_of_nonneg_right (hc n w) (abs_nonneg _)
  have hconv : ∀ᵐw∂μ.prod ν,Tendsto (fun n=>E n w) atTop (𝓝 0) := by
    apply ae_of_all
    intro w
    obtain ⟨N,hN⟩:=exists_nat_gt |F w.2 w.1|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnn:(N:ℝ)≤n:=by exact_mod_cast hn
    dsimp only [E]
    rw [clip_eq _ _ (by linarith),sub_self,zero_mul,abs_zero]
  have hlim:=tendsto_integral_of_dominated_convergence (μ:=μ.prod ν) (F:=E) (f:=fun _=>(0:ℝ))
    (fun w=>|(F w.2 w.1)^2*θ w.2 w.1|) (fun n=>(hEm n).aestronglyMeasurable)
    hi.abs (fun n=>ae_of_all _ (hdom n)) hconv
  simp only [integral_zero] at hlim
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>abs_nonneg _)) _ hlim
  intro n
  rw [integral_prod _ (hEi n)]
  apply integral_mono_ae ((hclipi n).integral_prod_left.sub hi.integral_prod_left).abs (hEi n).integral_prod_left
  filter_upwards [(hclipi n).prod_right_ae,hi.prod_right_ae] with ω hclipω hiω
  change |(∫s,(clip (n+1:ℝ) (F s ω))^2*θ s ω ∂ν)-(∫s,(F s ω)^2*θ s ω ∂ν)|≤_
  rw [←integral_sub hclipω hiω]
  simpa only [Real.norm_eq_abs,E,sub_mul] using
    (norm_integral_le_integral_norm (fun s=>(clip (n+1:ℝ) (F s ω))^2*θ s ω-(F s ω)^2*θ s ω) (μ:=ν))

end
end LSV
