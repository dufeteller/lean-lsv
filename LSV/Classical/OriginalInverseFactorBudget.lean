import LSV.Classical.OriginalTimewiseMomentBudgets

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The exact inverse-factor moment used by weak entropy coercivity is
uniform on the actual density family. The positive constant is chosen
before n and both finite-dimensional limits. -/
theorem classical_actual_uniform_inverse_factor_budget (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂activeTimeMeasure d.T,
        Integrable (fun z => L.density (t,z)/(g.timeEta (t,z.2))^2)
          (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
        (∫ z, L.density (t,z)/(g.timeEta (t,z.2))^2
          ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ Q := by
  obtain ⟨B,hB,hbudget⟩ := d.classical_actual_primitive_weight_moments_timewise
    hT lam hlam μ₀ hi₀ 2 2 (by norm_num)
  refine ⟨B+1,by linarith,?_⟩
  intro n
  dsimp only
  intro S L
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  have he : compactTimeMeasure d.T=activeTimeMeasure d.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm
  have hb := hbudget n S L
  rw [he] at hb
  have hw (w : ℝ × (ℝ × ℝ)) :
      |d.classicalPrimitiveWeight 2 n w|^(2:ℝ)=((g.timeEta (w.1,w.2.2))^2)⁻¹ := by
    change |(g.timeEta (w.1,w.2.2))⁻¹|^(2:ℝ)=_
    rw [Real.rpow_two,sq_abs,inv_pow]
  filter_upwards [hb] with t ht
  simp only [hw,← div_eq_mul_inv] at ht
  exact ⟨ht.1,ht.2.trans (by linarith)⟩

end OriginalLSVCoefficientValues
end
end LSV
