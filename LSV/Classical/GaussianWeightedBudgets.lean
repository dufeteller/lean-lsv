import LSV.Classical.OriginalUniformGaussian

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Gaussian domination yields an actual weighted occupation integral;
the integrability of the unbounded product is a conclusion. -/
theorem density_weight_budget_of_gaussian (L : S.StrongDensityLimit)
    (κ B C : ℝ) (hC : 0 ≤ C)
    (hgauss : Integrable (fun w => L.density w*Real.exp (κ*(w.2.2-g.initial.Ly/2)^2)) S.occupationBase)
    (hbudget : (∫ w, L.density w*Real.exp (κ*(w.2.2-g.initial.Ly/2)^2) ∂S.occupationBase) ≤ B)
    (W : ℝ × (ℝ × ℝ) → ℝ) (hW : Measurable W)
    (hbound : ∀ᵐ w ∂S.occupationBase,
      |W w| ≤ C*Real.exp (κ*(w.2.2-g.initial.Ly/2)^2)) :
    Integrable (fun w => L.density w*W w) S.occupationBase ∧
    Integrable (fun w => L.density w*|W w|) S.occupationBase ∧
      (∫ w, L.density w*|W w| ∂S.occupationBase) ≤ C*B := by
  have hp := L.nonnegative.filter_mono (ae_mono S.occupationBase_le)
  have hm : AEStronglyMeasurable (fun w => L.density w*W w) S.occupationBase :=
    (Lp.stronglyMeasurable L.density).aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hd : ∀ᵐ w ∂S.occupationBase,
      ‖L.density w*W w‖ ≤ C*(L.density w*Real.exp (κ*(w.2.2-g.initial.Ly/2)^2)) := by
    filter_upwards [hp,hbound] with w hwp hw
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hwp]
    simpa only [mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hw hwp
  have hi := (hgauss.const_mul C).mono' hm hd
  have he : (fun w => |L.density w*W w|) =ᵐ[S.occupationBase]
      (fun w => L.density w*|W w|) := by
    filter_upwards [hp] with w hw
    rw [abs_mul,abs_of_nonneg hw]
  have hiabs := hi.abs.congr he
  refine ⟨hi,hiabs,?_⟩
  have hh := integral_mono_ae hi.abs (hgauss.const_mul C) hd
  rw [integral_congr_ae he,integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hbudget hC)

end ClassicalSelectedFiniteDensitySequence
namespace OriginalLSVCoefficientValues

/-- Every common sub-Gaussian envelope becomes a uniform actual occupation
budget. The envelope may depend on both price and factor; only its growth
bound is uniform in price. No derivative or extra initial moment is used. -/
theorem classical_actual_uniform_weight_integrals (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ)))
    (W : ℕ → ℝ × (ℝ × ℝ) → ℝ) (hW : ∀ n, Measurable (W n))
    (hgrowth : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t x y,
      t ∈ Icc 0 d.T → x ∈ Icc 0 (2*driftTorusRadius n) → y ∈ Icc 0 (2*driftTorusRadius n) →
      |W n (t,(x,y))| ≤ C*Real.exp (e*(y-driftTorusRadius n)^2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      Integrable (fun w => L.density w*W n w) S.occupationBase ∧
      Integrable (fun w => L.density w*|W n w|) S.occupationBase ∧
        (∫ w, L.density w*|W n w| ∂S.occupationBase) ≤ B := by
  obtain ⟨κ,B,hκ,hB,hbudget⟩ := d.classical_actual_uniform_gaussian hT lam hlam μ₀ hi₀
  obtain ⟨C,hC,hgrowthC⟩ := hgrowth κ hκ
  refine ⟨C*(d.T*B),by positivity,?_⟩
  intro n
  dsimp only
  intro S L
  obtain ⟨_,hi,hb⟩ := hbudget n S L
  apply S.density_weight_budget_of_gaussian L κ (d.T*B) C hC hi hb (W n) (hW n)
  have ht : ∀ᵐ w ∂S.occupationBase, w.1 ∈ Icc 0 d.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hz : ∀ᵐ w ∂S.occupationBase,
      w.2 ∈ Ico 0 (2*driftTorusRadius n) ×ˢ Ico 0 (2*driftTorusRadius n) :=
    Measure.quasiMeasurePreserving_snd.ae (rectangleMeasure_ae_Ico _ _)
  filter_upwards [ht,hz] with w hwt hwz
  have hh := hgrowthC n w.1 w.2.1 w.2.2 hwt ⟨hwz.1.1,hwz.1.2.le⟩ ⟨hwz.2.1,hwz.2.2.le⟩
  change |W n w| ≤ C*Real.exp (κ*(w.2.2-(2*driftTorusRadius n)/2)^2)
  simpa only [show (2*driftTorusRadius n)/2=driftTorusRadius n by ring] using hh

end OriginalLSVCoefficientValues
end
end LSV
