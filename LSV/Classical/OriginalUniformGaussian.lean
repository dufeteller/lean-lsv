import LSV.Classical.ConcreteInitialGaussianBudget
import LSV.Classical.OriginalPeriodicExistence

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The centred one-sided drift constant is chosen before the torus,
scalar curve, initial smoothing and finite-system limits. No derivative of
b or moment of the initial price is used. -/
theorem classical_factor_generator_uniform_bounds (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ n lam (hlam : 0 ≤ lam)
      (μ₀ : ProbabilityMeasure (ℝ × ℝ)),
      let g := d.classicalScalarCurve hT n lam hlam μ₀
      (∀ t ∈ Icc 0 g.T, ∀ y ∈ Icc 0 g.initial.Ly,
        g.timeEta (t,y) ≤ d.etaMax) ∧
      (∀ t ∈ Icc 0 g.T, ∀ y ∈ Icc 0 g.initial.Ly,
        (y-g.initial.Ly/2)*g.timeDrift (t,y) ≤ Cd*(1+(y-g.initial.Ly/2)^2)) := by
  obtain ⟨Cd,hCd,hb⟩ := (originalDriftApproximation_properties d.T d.b
    d.b_measurable d.b_growth d.Cd d.Cd_nonneg d.b_one_sided).2.2.2.1
  refine ⟨Cd,hCd,?_⟩
  intro n lam hlam μ₀
  constructor
  · intro t ht y hy
    change originalDiffusionApproximation d.T d.etaMax n d.eta
      (t,y-(2*driftTorusRadius n)/2) ≤ d.etaMax
    exact ((originalDiffusionApproximation_properties d.T d.etaMax d.etaMax_pos
      d.eta d.eta_measurable d.eta_bounds d.eta_inverse_growth).2.2.1 n _).2
  · intro t ht y hy
    change y ∈ Icc 0 (2*driftTorusRadius n) at hy
    have habs : |y-driftTorusRadius n| ≤ driftTorusRadius n := by
      rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
    have h := hb n t (y-driftTorusRadius n) habs
    change (y-(2*driftTorusRadius n)/2)*
      originalDriftApproximation d.T n d.b (t,y-(2*driftTorusRadius n)/2) ≤
      Cd*(1+(y-(2*driftTorusRadius n)/2)^2)
    simpa only [show (2*driftTorusRadius n)/2=driftTorusRadius n by ring] using h

/-- The actual initial probability is identified from its constructed
periodised Gaussian density, not provided as an extra input. -/
theorem classicalScalarCurve_initial_gaussian (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    let g := d.classicalScalarCurve hT n lam hlam μ₀
    (g.initialTorusLaw : Measure (UnitAddTorus (Fin 2))) =
      gaussianMollifiedTorusLaw g.initial.Lx g.initial.Ly
        (initialGaussianVariance n lam) μ₀ := by
  exact (d.classicalScalarCurve hT n lam hlam μ₀).initialTorusLaw_gaussian
    (initialGaussianVariance n lam) (initialGaussianVariance_positive n lam hlam) μ₀ rfl

/-- Uniform Gaussian budgets for every actual periodic strong limit.
The exponent and bound precede n, S, L and t. The only initial integrability
is the original factor Gaussian moment; no initial price moment is imposed. -/
theorem classical_actual_uniform_gaussian (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) :
    ∃ κ B : ℝ, 0 < κ ∧ 0 ≤ B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      (∀ t ∈ Icc 0 d.T,
        Integrable (fun z : UnitAddTorus (Fin 2) =>
          Real.exp (κ*(ClassicalSelectedFiniteDensitySequence.circleFactorRepresentative g (z 1)-g.initial.Ly/2)^2))
          (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∧
        (∫ z, Real.exp (κ*(ClassicalSelectedFiniteDensitySequence.circleFactorRepresentative g (z 1)-g.initial.Ly/2)^2)
          ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))) ≤ B) ∧
      Integrable (fun w => L.density w*Real.exp (κ*(w.2.2-g.initial.Ly/2)^2)) S.occupationBase ∧
      (∫ w, L.density w*Real.exp (κ*(w.2.2-g.initial.Ly/2)^2)
        ∂S.occupationBase) ≤ d.T*B := by
  obtain ⟨Cd,hCd,hbounds⟩ := d.classical_factor_generator_uniform_bounds hT
  let κ := (2/Real.pi)^2*factorRiccati (factorGaussianConstant Cd d.etaMax) d.etaMax lam d.T
  let B := Real.exp lam*(∫ z, Real.exp (2*lam*z.2^2) ∂(μ₀ : Measure (ℝ × ℝ)))*
      ((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ)))
  have hκ : 0 < κ := mul_pos (sq_pos_of_pos (div_pos (by norm_num) Real.pi_pos))
    (factorRiccati_positive _ _ _ _ (factorGaussianConstant_positive _ _ hCd) hlam hT.le)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine ⟨κ,B,hκ,hB,?_⟩
  intro n
  dsimp only
  intro S L
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  have hinit := d.classicalScalarCurve_initial_gaussian hT n lam hlam.le μ₀
  have hε := (initialGaussianVariance_positive n lam hlam.le).le
  have hsmall := (initialGaussianVariance_small n lam hlam.le).2
  obtain ⟨hη,hb⟩ := hbounds n lam hlam.le μ₀
  constructor
  · intro t ht
    exact (S.actual_gaussian_general_initial hg L Cd d.etaMax (initialGaussianVariance n lam)
      lam hCd hε hlam hsmall μ₀ hi₀ hη hb hinit t ht).2
  · exact S.actual_gaussian_density_budget hg L Cd d.etaMax (initialGaussianVariance n lam)
      lam hCd hε hlam hsmall μ₀ hi₀ hη hb hinit


/-- A concrete family of periodic solutions with one common Gaussian
budget. The selected finite systems and their strong limits are constructed;
neither a nonlinear solution nor a moment estimate is assumed. -/
theorem original_periodic_gaussian_laws (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) :
    ∃ κ B : ℝ, 0 < κ ∧ 0 ≤ B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
      ∃ S : ClassicalSelectedFiniteDensitySequence g, ∃ L : S.StrongDensityLimit,
      Continuous (S.torusLawReal hg L) ∧ S.torusLawReal hg L 0=g.initialTorusLaw ∧
      (∀ t ∈ Icc 0 d.T,
        Integrable (fun z : UnitAddTorus (Fin 2) =>
          Real.exp (κ*(ClassicalSelectedFiniteDensitySequence.circleFactorRepresentative g (z 1)-g.initial.Ly/2)^2))
          (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∧
        (∫ z, Real.exp (κ*(ClassicalSelectedFiniteDensitySequence.circleFactorRepresentative g (z 1)-g.initial.Ly/2)^2)
          ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))) ≤ B) ∧
      Integrable (fun w => L.density w*Real.exp (κ*(w.2.2-g.initial.Ly/2)^2)) S.occupationBase ∧
      (∫ w, L.density w*Real.exp (κ*(w.2.2-g.initial.Ly/2)^2)
        ∂S.occupationBase) ≤ d.T*B := by
  obtain ⟨κ,B,hκ,hB,hbudget⟩ := d.classical_actual_uniform_gaussian hT lam hlam μ₀ hi₀
  refine ⟨κ,B,hκ,hB,?_⟩
  intro n
  dsimp only
  obtain ⟨S,L,hL⟩ := d.original_periodic_calibrated_law hT n lam hlam.le μ₀
  exact ⟨S,L,hL.1,hL.2.1,hbudget n S L⟩

end OriginalLSVCoefficientValues
end
end LSV
