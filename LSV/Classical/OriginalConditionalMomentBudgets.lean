import LSV.Classical.OriginalTimewiseMomentBudgets
import LSV.Classical.ActualTimewiseConditionalBudgets

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- All four conditional moment bounds for the actual original-coefficient
family. The primitive moments and conditional laws concern the SAME density.
The common constant is chosen before n, S, L and the a.e. time variable. -/
theorem classical_actual_uniform_conditional_budgets (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ)))
    (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      let μ := volume.restrict (Icc 0 g.initial.Lx)
      let ν := volume.restrict (Icc 0 g.initial.Ly)
      ∀ᵐ t ∂activeTimeMeasure d.T,
      let P := fun z => L.density (t,z)
      let W := fun z => g.timeV (t,z)
      let Q := fun x => g.q (t,x)
      let M := Calibration.conditionalMoment (ν := ν) P W Q
      let K := fun x => M x*Calibration.conditionalMoment (ν := ν) P (fun z => (W z)⁻¹) Q x-1
      Integrable (fun z => (W z/M z.1)^β*P z) (μ.prod ν) ∧
      Integrable (fun z => ((W z/M z.1)⁻¹)^β*P z) (μ.prod ν) ∧
      (∫ z, (W z/M z.1)^β*P z ∂μ.prod ν) ≤ C ∧
      (∫ z, ((W z/M z.1)⁻¹)^β*P z ∂μ.prod ν) ≤ C ∧
      (∀ᵐ x ∂μ, 0 ≤ K x) ∧
      Integrable (fun x => Q x*(1+K x)^β) μ ∧
      Integrable (fun x => Q x*(K x)^β) μ ∧
      (∫ x, Q x*(1+K x)^β ∂μ) ≤ C ∧
      (∫ x, Q x*(K x)^β ∂μ) ≤ C := by
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨BP,hBP,hplus⟩ := d.classical_actual_primitive_weight_moments_timewise
    hT lam hlam μ₀ hi₀ 0 (β*A) (mul_nonneg hβ0 hAB.pos.le)
  obtain ⟨BM,hBM,hminus⟩ := d.classical_actual_primitive_weight_moments_timewise
    hT lam hlam μ₀ hi₀ 1 (β*B) (mul_nonneg hβ0 hAB.symm.pos.le)
  refine ⟨BP^(1/A)*BM^(1/B),mul_nonneg (Real.rpow_nonneg hBP _) (Real.rpow_nonneg hBM _),?_⟩
  intro n
  dsimp only
  intro S L
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  have he : compactTimeMeasure d.T=activeTimeMeasure d.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm
  have hp := hplus n S L
  have hm := hminus n S L
  rw [he] at hp hm
  have hV (w : ℝ × (ℝ × ℝ)) : |d.classicalPrimitiveWeight 0 n w|=g.timeV w := by
    change |g.timeV w|=g.timeV w
    exact abs_of_pos ((g.coeff w.1).pV w.2)
  have hVi (w : ℝ × (ℝ × ℝ)) : |d.classicalPrimitiveWeight 1 n w|=(g.timeV w)⁻¹ := by
    change |(g.timeV w)⁻¹|=(g.timeV w)⁻¹
    exact abs_of_pos (inv_pos.mpr ((g.coeff w.1).pV w.2))
  have hp0 := Measure.ae_ae_of_ae_prod
    (L.nonnegative.filter_mono (ae_mono (show
      (activeTimeMeasure d.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly) ≤
      (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly) from
        Measure.prod_mono Measure.restrict_le_self le_rfl)))
  have hc := S.actual_timewise_conditional_budgets hg L β A B hβ hAB
  filter_upwards [hp,hm,hp0,hc] with t hpt hmt hnonneg hct
  dsimp only at hct ⊢
  have hpb : (∫ z, (g.timeV (t,z))^(β*A)*L.density (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ BP := by
    simpa only [hV,mul_comm] using hpt.2
  have hmb : (∫ z, ((g.timeV (t,z))⁻¹)^(β*B)*L.density (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ BM := by
    simpa only [hVi,mul_comm] using hmt.2
  have hpnonneg : 0 ≤ ∫ z, (g.timeV (t,z))^(β*A)*L.density (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly :=
    integral_nonneg_of_ae (hnonneg.mono (fun z hz =>
      mul_nonneg (Real.rpow_nonneg ((g.coeff t).pV z).le _) hz))
  have hmnonneg : 0 ≤ ∫ z, ((g.timeV (t,z))⁻¹)^(β*B)*L.density (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly :=
    integral_nonneg_of_ae (hnonneg.mono (fun z hz =>
      mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr ((g.coeff t).pV z).le) _) hz))
  have hb := mul_le_mul
    (Real.rpow_le_rpow hpnonneg hpb (one_div_nonneg.mpr hAB.pos.le))
    (Real.rpow_le_rpow hmnonneg hmb (one_div_nonneg.mpr hAB.symm.pos.le))
    (Real.rpow_nonneg hmnonneg _) (Real.rpow_nonneg hBP _)
  exact ⟨hct.1,hct.2.1,hct.2.2.1.trans hb,hct.2.2.2.1.trans hb,
    hct.2.2.2.2.1,hct.2.2.2.2.2.1,hct.2.2.2.2.2.2.1,
    hct.2.2.2.2.2.2.2.1.trans hb,hct.2.2.2.2.2.2.2.2.trans hb⟩

end OriginalLSVCoefficientValues
end
end LSV
