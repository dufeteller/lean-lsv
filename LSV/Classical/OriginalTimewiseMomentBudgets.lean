import LSV.Classical.OriginalCoefficientMomentBudgets
import LSV.Classical.GaussianTimewiseBudgets

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Common primitive growth gives a uniform-in-time density moment, not
only an integrated occupation estimate. Real powers preserve all the book's
strict exponent ranges. -/
theorem classical_actual_uniform_weight_powers_timewise (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ)))
    (W : ℕ → ℝ × (ℝ × ℝ) → ℝ) (hW : ∀ n, Measurable (W n))
    (hgrowth : d.HasClassicalGrowth W) (r : ℝ) (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂compactTimeMeasure d.T,
      Integrable (fun z => L.density (t,z)*|W n (t,z)|^r)
        (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
        (∫ z, L.density (t,z)*|W n (t,z)|^r
          ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ B := by
  obtain ⟨κ,B,hκ,hB,hgauss⟩ := d.classical_actual_uniform_gaussian_timewise hT lam hlam μ₀ hi₀
  obtain ⟨C,hC,hbound⟩ := hgrowth.rpow r hr κ hκ
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  intro n
  dsimp only
  intro S L
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  have hp := Measure.ae_ae_of_ae_prod (L.nonnegative.filter_mono (ae_mono S.occupationBase_le))
  filter_upwards [hgauss n S L,hp,ae_restrict_mem measurableSet_Icc] with t hgt hpt ht
  have hm : AEStronglyMeasurable (fun z => L.density (t,z)*|W n (t,z)|^r)
      (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    ((Lp.stronglyMeasurable L.density).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      (((hW n).comp (measurable_const.prodMk measurable_id)).norm.pow_const r).aestronglyMeasurable
  have hd : ∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,
      ‖L.density (t,z)*|W n (t,z)|^r‖ ≤
        C*(L.density (t,z)*Real.exp (κ*(z.2-g.initial.Ly/2)^2)) := by
    filter_upwards [hpt,rectangleMeasure_ae_Ico g.initial.Lx g.initial.Ly] with z hpz hz
    have hh := hbound n t z.1 z.2 ht ⟨hz.1.1,hz.1.2.le⟩ ⟨hz.2.1,hz.2.2.le⟩
    simp only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)] at hh
    have he : g.initial.Ly/2=driftTorusRadius n := by change (2*driftTorusRadius n)/2=_; ring
    rw [he,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpz (Real.rpow_nonneg (abs_nonneg _) r))]
    nlinarith [mul_le_mul_of_nonneg_left hh hpz]
  have hi := (hgt.1.const_mul C).mono' hm hd
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi (hgt.1.const_mul C)
    (hd.mono (fun z hz => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hz)))
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hgt.2 hC)

/-- Uniform-in-time moments of the four concrete original coefficient
approximations. The constants precede the growing torus and both finite
system limits; no coefficient envelope remains assumed. -/
theorem classical_actual_primitive_weight_moments_timewise (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) (i : Fin 4) (r : ℝ) (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂compactTimeMeasure d.T,
      Integrable (fun z => L.density (t,z)*|d.classicalPrimitiveWeight i n (t,z)|^r)
        (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
        (∫ z, L.density (t,z)*|d.classicalPrimitiveWeight i n (t,z)|^r
          ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ B :=
  d.classical_actual_uniform_weight_powers_timewise hT lam hlam μ₀ hi₀
    (d.classicalPrimitiveWeight i)
    (fun n => d.classicalPrimitiveWeight_measurable hT n lam hlam.le μ₀ i)
    (d.classicalPrimitiveWeight_growth i) r hr

end OriginalLSVCoefficientValues
end
end LSV
