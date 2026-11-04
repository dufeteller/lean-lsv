import LSV.Classical.ActualTimewiseFluxMass
import LSV.Classical.OriginalTimewiseMomentBudgets
import LSV.Classical.TorusCovarianceCoefficients

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem classical_price_global_bounds (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (n : ℕ) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (t x : ℝ) :
    d.amin≤(d.classicalScalarCurve hT n lam hlam μ₀).a (t,x) ∧
    (d.classicalScalarCurve hT n lam hlam μ₀).a (t,x)≤d.amax := by
  have hv := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax
    d.a d.a_bounds
  exact joinedCoefficientApproximation_bounds n (extendedFactorDiffusion d.T d.amin d.a)
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable)
    d.amin d.amax d.amin ⟨le_rfl,d.amin_le_amax⟩ hv t (x-driftTorusRadius n)

theorem classical_eta_global_bounds (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (n : ℕ) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (t y : ℝ) :
    0<(d.classicalScalarCurve hT n lam hlam μ₀).timeEta (t,y) ∧
    (d.classicalScalarCurve hT n lam hlam μ₀).timeEta (t,y)≤d.etaMax := by
  change 0<(d.rectangleCoefficients n t).eta y ∧ (d.rectangleCoefficients n t).eta y≤d.etaMax
  rw [(d.rectangleCoefficients_identification n t).2.1]
  exact (originalDiffusionApproximation_properties d.T d.etaMax d.etaMax_pos
    d.eta d.eta_measurable d.eta_bounds d.eta_inverse_growth).2.2.1
      n (t,y-driftTorusRadius n)

/-- The first absolute drift moment is uniformly bounded under the
constructed laws at almost every time. A spatial supremum of b is never
used. The Gaussian moment in the original hypotheses supplies the bound. -/
theorem classical_actual_uniform_law_drift_budget (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ))) :
    ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂compactTimeMeasure d.T,
        Integrable (fun z => S.torusFactorDrift (t,z))
          (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∧
        (∫ z, |S.torusFactorDrift (t,z)|
          ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤B := by
  obtain ⟨B,hB,hbudget⟩ := d.classical_actual_primitive_weight_moments_timewise
    hT lam hlam μ₀ hi₀ 3 1 (by norm_num)
  refine ⟨B,hB,?_⟩
  intro n
  dsimp only
  intro S L
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  have hp0 := L.nonnegative.filter_mono (ae_mono S.occupationBase_le)
  have hi : Integrable (fun w => L.density w*|g.timeFactorDrift w|) S.occupationBase := by
    apply (S.timeFactorDrift_weighted_integrable hg L).abs.congr
    filter_upwards [hp0] with w hw
    simp only [abs_mul,abs_of_nonneg hw]
    rfl
  have ht := S.quotientField_timewise_integral hg L (fun w => |g.timeFactorDrift w|)
    (ClassicalSelectedFiniteDensitySequence.timeFactorDrift_measurable hg).norm hi
  filter_upwards [ht,hbudget n S L,(S.torusFactorDrift_law_integrable hg L).ae_of_compProd]
    with t he hb hi
  refine ⟨hi,?_⟩
  have he' : (∫ z, |S.torusFactorDrift (t,z)|
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))=
      ∫ z, L.density (t,z)*|g.timeFactorDrift (t,z)|
        ∂rectangleMeasure g.initial.Lx g.initial.Ly := he
  rw [he']
  have heDrift : d.classicalPrimitiveWeight 3 n=g.timeFactorDrift := rfl
  simpa only [Real.rpow_one,heDrift] using hb.2

/-- Calibration gives the uniform expected price variance of the same
constructed nonlinear laws; no inverse-M moment is an input. -/
theorem classical_actual_law_variance_budget (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (n : ℕ) (lam : ℝ) (hlam : 0≤lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let g := d.classicalScalarCurve hT n lam hlam μ₀
    let hg := d.classicalScalarCurve_profile hT n lam hlam μ₀
    ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂compactTimeMeasure d.T,
        Integrable (fun z => S.torusEffectiveVariance L (t,z))
          (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∧
        (∫ z, S.torusEffectiveVariance L (t,z)
          ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤d.amax := by
  intro g hg S L
  exact S.actual_variance_moment_timewise hg L d.amax
    (fun t _ x => (d.classical_price_global_bounds hT n lam hlam μ₀ t x).2)

end OriginalLSVCoefficientValues
end
end LSV
