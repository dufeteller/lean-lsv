import LSV.Classical.GaussianWeightedBudgets
import LSV.Classical.ActualConditionalPowerMoments

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Common sub-Gaussian envelopes in the actual rectangular coordinates. -/
def HasClassicalGrowth (d : OriginalLSVCoefficientValues)
    (W : ℕ → ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t x y,
    t ∈ Icc 0 d.T → x ∈ Icc 0 (2*driftTorusRadius n) → y ∈ Icc 0 (2*driftTorusRadius n) →
    |W n (t,(x,y))| ≤ C*Real.exp (e*(y-driftTorusRadius n)^2)

/-- Real, not only integer, powers preserve the same sub-Gaussian class. -/
theorem HasClassicalGrowth.rpow {d : OriginalLSVCoefficientValues}
    {W : ℕ → ℝ × (ℝ × ℝ) → ℝ} (hW : d.HasClassicalGrowth W)
    (r : ℝ) (hr : 0 ≤ r) : d.HasClassicalGrowth (fun n w => |W n w|^r) := by
  intro e he
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · subst r
    refine ⟨1,by norm_num,?_⟩
    intro n t x y ht hx hy
    simpa using Real.one_le_exp (show 0 ≤ e*(y-driftTorusRadius n)^2 by positivity)
  · obtain ⟨C,hC,hb⟩ := hW (e/r) (div_pos he hrpos)
    refine ⟨C^r,Real.rpow_nonneg hC r,?_⟩
    intro n t x y ht hx hy
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    calc
      |W n (t,(x,y))|^r ≤ (C*Real.exp ((e/r)*(y-driftTorusRadius n)^2))^r :=
        Real.rpow_le_rpow (abs_nonneg _) (hb n t x y ht hx hy) hr
      _ = C^r*Real.exp (e*(y-driftTorusRadius n)^2) := by
        rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2
        field_simp

def classicalVarianceField (d : OriginalLSVCoefficientValues) (n : ℕ)
    (w : ℝ × (ℝ × ℝ)) : ℝ := (d.rectangleCoefficients n w.1).V w.2

def classicalInverseVarianceField (d : OriginalLSVCoefficientValues) (n : ℕ)
    (w : ℝ × (ℝ × ℝ)) : ℝ := ((d.rectangleCoefficients n w.1).V w.2)⁻¹

def classicalInverseDiffusionField (d : OriginalLSVCoefficientValues) (n : ℕ)
    (w : ℝ × (ℝ × ℝ)) : ℝ := ((d.rectangleCoefficients n w.1).eta w.2.2)⁻¹

def classicalDriftField (d : OriginalLSVCoefficientValues) (n : ℕ)
    (w : ℝ × (ℝ × ℝ)) : ℝ := (d.rectangleCoefficients n w.1).b w.2.2

/-- The actual variance retains its price dependence throughout the bound. -/
theorem classical_variance_fields_growth (d : OriginalLSVCoefficientValues) :
    d.HasClassicalGrowth d.classicalVarianceField ∧
    d.HasClassicalGrowth d.classicalInverseVarianceField := by
  have hg := (originalVarianceApproximation_two_sided_growth d.T d.ell
    d.ell_measurable d.ell_subquadratic).2
  constructor
  · intro e he
    obtain ⟨C,hC,hb⟩ := hg e he
    refine ⟨C,hC.le,?_⟩
    intro n t x y ht hx hy
    have hp : 0 < d.classicalVarianceField n (t,(x,y)) := (d.rectangleCoefficients n t).pV _
    rw [abs_of_pos hp]
    change originalVarianceApproximation d.T n d.ell
      (t,(x-(2*driftTorusRadius n)/2,y-(2*driftTorusRadius n)/2)) ≤ _
    simpa only [show (2*driftTorusRadius n)/2=driftTorusRadius n by ring] using
      (hb n (t,(x-driftTorusRadius n,y-driftTorusRadius n))).1
  · intro e he
    obtain ⟨C,hC,hb⟩ := hg e he
    refine ⟨C,hC.le,?_⟩
    intro n t x y ht hx hy
    have hp : 0 < d.classicalInverseVarianceField n (t,(x,y)) :=
      inv_pos.mpr ((d.rectangleCoefficients n t).pV _)
    rw [abs_of_pos hp]
    change (originalVarianceApproximation d.T n d.ell
      (t,(x-(2*driftTorusRadius n)/2,y-(2*driftTorusRadius n)/2)))⁻¹ ≤ _
    simpa only [show (2*driftTorusRadius n)/2=driftTorusRadius n by ring] using
      (hb n (t,(x-driftTorusRadius n,y-driftTorusRadius n))).2

theorem classical_inverse_diffusion_growth (d : OriginalLSVCoefficientValues) :
    d.HasClassicalGrowth d.classicalInverseDiffusionField := by
  intro e he
  obtain ⟨C,hC,hb⟩ := (originalDiffusionApproximation_properties d.T d.etaMax d.etaMax_pos
    d.eta d.eta_measurable d.eta_bounds d.eta_inverse_growth).2.2.2.1 e he
  refine ⟨C,hC.le,?_⟩
  intro n t x y ht hx hy
  have hp : 0 < d.classicalInverseDiffusionField n (t,(x,y)) :=
    inv_pos.mpr ((d.rectangleCoefficients n t).peta _)
  rw [abs_of_pos hp]
  change (originalDiffusionApproximation d.T d.etaMax n d.eta
    (t,y-(2*driftTorusRadius n)/2))⁻¹ ≤ _
  simpa only [show (2*driftTorusRadius n)/2=driftTorusRadius n by ring] using
    hb n t (y-driftTorusRadius n)

theorem classical_drift_growth (d : OriginalLSVCoefficientValues) :
    d.HasClassicalGrowth d.classicalDriftField := by
  intro e he
  obtain ⟨C,hC,hb⟩ := (originalDriftApproximation_properties d.T d.b d.b_measurable
    d.b_growth d.Cd d.Cd_nonneg d.b_one_sided).2.2.1 e he
  refine ⟨C,hC,?_⟩
  intro n t x y ht hx hy
  have hcenter : |y-driftTorusRadius n| ≤ driftTorusRadius n := by
    rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
  change |originalDriftApproximation d.T n d.b
    (t,y-(2*driftTorusRadius n)/2)| ≤ _
  simpa only [show (2*driftTorusRadius n)/2=driftTorusRadius n by ring] using
    hb n t (y-driftTorusRadius n) hcenter

/-- Every finite nonnegative real power has a common occupation bound. -/
theorem classical_actual_uniform_weight_powers (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ)))
    (W : ℕ → ℝ × (ℝ × ℝ) → ℝ) (hW : ∀ n, Measurable (W n))
    (hgrowth : d.HasClassicalGrowth W) (r : ℝ) (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      Integrable (fun w => L.density w*|W n w|^r) S.occupationBase ∧
        (∫ w, L.density w*|W n w|^r ∂S.occupationBase) ≤ B := by
  obtain ⟨B,hB,h⟩ := d.classical_actual_uniform_weight_integrals hT lam hlam μ₀ hi₀
    (fun n w => |W n w|^r) (fun n => ((hW n).norm.pow_const r)) (hgrowth.rpow r hr)
  refine ⟨B,hB,?_⟩
  intro n
  dsimp only
  intro S L
  have hh := h n S L
  refine ⟨hh.1,?_⟩
  simpa only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)] using hh.2.2


/-- The four primitive weights required by the common coefficient budgets:
variance, inverse variance, inverse factor diffusion, and drift. -/
def classicalPrimitiveWeight (d : OriginalLSVCoefficientValues) (i : Fin 4) :
    ℕ → ℝ × (ℝ × ℝ) → ℝ :=
  ![d.classicalVarianceField,d.classicalInverseVarianceField,
    d.classicalInverseDiffusionField,d.classicalDriftField] i

theorem classicalPrimitiveWeight_growth (d : OriginalLSVCoefficientValues) (i : Fin 4) :
    d.HasClassicalGrowth (d.classicalPrimitiveWeight i) := by
  fin_cases i
  · exact d.classical_variance_fields_growth.1
  · exact d.classical_variance_fields_growth.2
  · exact d.classical_inverse_diffusion_growth
  · exact d.classical_drift_growth

theorem classicalPrimitiveWeight_measurable (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (i : Fin 4) :
    Measurable (d.classicalPrimitiveWeight i n) := by
  have hg := d.classicalScalarCurve_profile hT n lam hlam μ₀
  fin_cases i
  · change Measurable (fun w : ℝ × (ℝ × ℝ) => (d.rectangleCoefficients n w.1).V w.2)
    exact hg.V.continuous.measurable
  · change Measurable (fun w : ℝ × (ℝ × ℝ) => ((d.rectangleCoefficients n w.1).V w.2)⁻¹)
    exact hg.V.continuous.measurable.inv
  · change Measurable (fun w : ℝ × (ℝ × ℝ) => ((d.rectangleCoefficients n w.1).eta w.2.2)⁻¹)
    have he : Measurable (fun w : ℝ × ℝ => (d.rectangleCoefficients n w.1).eta w.2) :=
      hg.eta.continuous.measurable
    exact (he.comp (measurable_fst.prodMk measurable_snd.snd)).inv
  · change Measurable (fun w : ℝ × (ℝ × ℝ) => (d.rectangleCoefficients n w.1).b w.2.2)
    have hb : Measurable (fun w : ℝ × ℝ => (d.rectangleCoefficients n w.1).b w.2) :=
      hg.drift.continuous.measurable
    exact hb.comp (f := fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.2))
      (measurable_fst.prodMk measurable_snd.snd)

/-- Actual primitive coefficient moments with arbitrary finite real order.
All growth and measurability premises have been discharged from the original
data. The index 0/1/2/3 denotes V, inverse V, inverse eta, and b. -/
theorem classical_actual_primitive_weight_moments (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) (i : Fin 4) (r : ℝ) (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      Integrable (fun w => L.density w*|d.classicalPrimitiveWeight i n w|^r) S.occupationBase ∧
        (∫ w, L.density w*|d.classicalPrimitiveWeight i n w|^r ∂S.occupationBase) ≤ B :=
  d.classical_actual_uniform_weight_powers hT lam hlam μ₀ hi₀
    (d.classicalPrimitiveWeight i)
    (fun n => d.classicalPrimitiveWeight_measurable hT n lam hlam.le μ₀ i)
    (d.classicalPrimitiveWeight_growth i) r hr

end OriginalLSVCoefficientValues
end
end LSV
