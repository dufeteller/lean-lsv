import LSV.PeriodicGaussianLawIdentity
import LSV.OriginalGaussianInitialAssembly

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Uniform initial bound on the actual density. Only the original initial
Gaussian moment is required; the period is absent from the upper bound. -/
theorem gaussianInitialDensity_lyapunov_bound (Lx Ly ε lam : ℝ)
    (hx : 0 < Lx) (hy : 0 < Ly) (he : 0 < ε) (hl : 0 < lam)
    (hsmall : 8*lam*ε ≤ 1) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ))) :
    (∫ z, gaussianInitialDensity Lx Ly ε hx hy he μ₀ z*
      Real.exp (lam*centeredFactorTest Ly z.2) ∂rectangleMeasure Lx Ly) ≤
    Real.exp lam*(∫ z, Real.exp (2*lam*z.2^2) ∂(μ₀ : Measure (ℝ × ℝ)))*
      ((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ))) := by
  have hχ : Continuous (fun z : ℝ × ℝ => centeredFactorTest Ly z.2) :=
    (centeredFactorTest_smooth Ly).continuous.comp continuous_snd
  have hp : PeriodicXY (fun z : ℝ × ℝ => centeredFactorTest Ly z.2) Lx Ly :=
    ⟨fun _ _ => rfl,fun _ => centeredFactorTest_periodic Ly hy⟩
  obtain ⟨H,hH⟩ := periodic_test_descends Lx Ly hx hy _ hχ hp
  have hb := (gaussian_mixture_initial_bound Lx Ly ε lam hy he.le hl hsmall μ₀ hi₀ H hH).2
  rw [← gaussianInitialDensity_torusLaw Lx Ly ε hx hy he μ₀,
    integral_map_of_stronglyMeasurable (normalizedTorusPoint_continuous _ _).measurable
      (show Continuous (fun z => Real.exp (lam*H z)) by fun_prop).stronglyMeasurable,
    integral_withDensity_ofReal _ _
      (gaussianInitialDensity_smooth Lx Ly ε hx hy he μ₀).continuous.aemeasurable
      (ae_of_all _ (fun z => (gaussianInitialDensity_positive Lx Ly ε hx hy he μ₀ z).le))] at hb
  simpa only [hH] using hb

/-- The periodic Lyapunov bound controls the physical, centred Gaussian
moment on the fundamental rectangle, including both boundary faces. -/
theorem gaussianInitialDensity_gaussian_bound (Lx Ly ε lam : ℝ)
    (hx : 0 < Lx) (hy : 0 < Ly) (he : 0 < ε) (hl : 0 < lam)
    (hsmall : 8*lam*ε ≤ 1) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ))) :
    let p := gaussianInitialDensity Lx Ly ε hx hy he μ₀
    let κ := (2/Real.pi)^2*lam
    Integrable (fun z => p z*Real.exp (κ*(z.2-Ly/2)^2)) (rectangleMeasure Lx Ly) ∧
    (∫ z, p z*Real.exp (κ*(z.2-Ly/2)^2) ∂rectangleMeasure Lx Ly) ≤
    Real.exp lam*(∫ z, Real.exp (2*lam*z.2^2) ∂(μ₀ : Measure (ℝ × ℝ)))*
      ((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ))) := by
  dsimp only
  let p := gaussianInitialDensity Lx Ly ε hx hy he μ₀
  have hc : Continuous p := (gaussianInitialDensity_smooth Lx Ly ε hx hy he μ₀).continuous
  have h₁ : Continuous (fun z => p z*Real.exp ((2/Real.pi)^2*lam*(z.2-Ly/2)^2)) :=
    hc.mul (by fun_prop)
  have h₂ : Continuous (fun z => p z*Real.exp (lam*centeredFactorTest Ly z.2)) :=
    hc.mul (Real.continuous_exp.comp (continuous_const.mul
      ((centeredFactorTest_smooth Ly).continuous.comp continuous_snd)))
  have hi := continuous_rect_integrable Lx Ly (fun x y => p (x,y)*
    Real.exp ((2/Real.pi)^2*lam*(y-Ly/2)^2)) h₁
  refine ⟨hi,?_⟩
  apply (integral_mono_ae hi
    (continuous_rect_integrable Lx Ly (fun x y => p (x,y)*Real.exp (lam*centeredFactorTest Ly y)) h₂) ?_).trans
    (gaussianInitialDensity_lyapunov_bound Lx Ly ε lam hx hy he hl hsmall μ₀ hi₀)
  filter_upwards [rectangleMeasure_ae_Ico Lx Ly] with z hz
  apply mul_le_mul_of_nonneg_left _ (gaussianInitialDensity_positive Lx Ly ε hx hy he μ₀ z).le
  apply Real.exp_le_exp.mpr
  have hh := factorPeriodicU_lower (Real.pi/Ly) (z.2-Ly/2) (div_pos Real.pi_pos hy)
    (centeredFactorTest_domain Ly z.2 hy ⟨hz.2.1,hz.2.2.le⟩)
  simpa only [centeredFactorTest,mul_assoc,mul_left_comm lam] using
    mul_le_mul_of_nonneg_left hh hl.le

/-- A fully concrete initial bound on every expanding torus, using the
variance schedule already constructed from the original Gaussian exponent. -/
theorem OriginalLSVCoefficientValues.initialData_gaussian_uniform
    (d : OriginalLSVCoefficientValues) (lam : ℝ) (hl : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (n : ℕ) :
    let D := d.initialData n lam hl.le μ₀
    Integrable (fun z => D.p z*Real.exp ((2/Real.pi)^2*lam*(z.2-D.Ly/2)^2))
      (rectangleMeasure D.Lx D.Ly) ∧
    (∫ z, D.p z*Real.exp ((2/Real.pi)^2*lam*(z.2-D.Ly/2)^2)
      ∂rectangleMeasure D.Lx D.Ly) ≤
    Real.exp lam*(∫ z, Real.exp (2*lam*z.2^2) ∂(μ₀ : Measure (ℝ × ℝ)))*
      ((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ))) := by
  exact gaussianInitialDensity_gaussian_bound _ _ _ lam
    (d.rectangleCoefficients n 0).hLx (d.rectangleCoefficients n 0).hLy
    (initialGaussianVariance_positive n lam hl.le) hl
    (initialGaussianVariance_small n lam hl.le).2 μ₀ hi₀

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- The previous occupation budget now accepts the constructed initial
density itself. There is no assumed equality of initial measures. Existence
of the scalar curve and the fixed-torus strong limit remain separate tasks. -/
theorem actual_gaussian_density_budget_from_initialDensity (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (Cd ηmax ε l₀ : ℝ)
    (hCd : 0≤Cd) (he : 0<ε) (hl : 0<l₀) (hεsmall : 8*l₀*ε≤1)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*l₀*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (hη : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly, g.timeEta (t,y)≤ηmax)
    (hb : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly,
      (y-g.initial.Ly/2)*g.timeDrift (t,y)≤Cd*(1+(y-g.initial.Ly/2)^2))
    (hp : g.initial.p=gaussianInitialDensity g.initial.Lx g.initial.Ly ε
      g.initial.hLx g.initial.hLy he μ₀) :
    let κ := (2/Real.pi)^2*factorRiccati (factorGaussianConstant Cd ηmax) ηmax l₀ g.T
    let F := fun w : ℝ × (ℝ × ℝ) => Real.exp (κ*(w.2.2-g.initial.Ly/2)^2)
    Integrable (fun w => L.density w*F w) S.occupationBase ∧
    (∫ w, L.density w*F w ∂S.occupationBase)≤
      g.T*(Real.exp l₀*(∫ z, Real.exp (2*l₀*z.2^2) ∂(μ₀ : Measure (ℝ × ℝ)))*
        ((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ)))) := by
  exact S.actual_gaussian_density_budget hg L Cd ηmax ε l₀ hCd he.le hl hεsmall μ₀ hi₀ hη hb
    (g.initialTorusLaw_gaussian ε he μ₀ hp)

end SelectedFiniteDensitySequence
end
end LSV
