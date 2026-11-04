import LSV.GeneralInitialGaussian
import LSV.Classical.ActualUniformGaussian

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The actual Gaussian estimate for the book's general initial-law
class. The original initial exponential moment replaces the point-mass
constant; no point-mass assumption is introduced. -/
theorem actual_gaussian_general_initial (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (Cd ηmax ε l₀ : ℝ)
    (hCd : 0≤Cd) (hε : 0≤ε) (hl : 0<l₀) (hεsmall : 8*l₀*ε≤1)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*l₀*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (hη : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly, g.timeEta (t,y)≤ηmax)
    (hb : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly,
      (y-g.initial.Ly/2)*g.timeDrift (t,y)≤Cd*(1+(y-g.initial.Ly/2)^2))
    (hinit : (g.initialTorusLaw : Measure (UnitAddTorus (Fin 2)))=
      gaussianMollifiedTorusLaw g.initial.Lx g.initial.Ly ε μ₀)
    (t : ℝ) (ht : t∈Icc 0 g.T) :
    let κ := (2/Real.pi)^2*factorRiccati (factorGaussianConstant Cd ηmax) ηmax l₀ g.T
    let y := fun z : UnitAddTorus (Fin 2) => circleFactorRepresentative g (z 1)-g.initial.Ly/2
    0<κ ∧ Integrable (fun z => Real.exp (κ*(y z)^2))
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∧
    (∫ z, Real.exp (κ*(y z)^2) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤
      Real.exp l₀*(∫ z, Real.exp (2*l₀*z.2^2) ∂(μ₀ : Measure (ℝ × ℝ)))*
        ((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ))) := by
  let χ := centeredFactorTest g.initial.Ly
  have hχ := centeredFactorTest_smooth g.initial.Ly
  have hper : PeriodicXY (fun z : ℝ × ℝ => χ z.2) g.initial.Lx g.initial.Ly :=
    ⟨fun _ _ => rfl,fun _ => centeredFactorTest_periodic _ g.initial.hLy⟩
  obtain ⟨H,hH⟩ := periodic_test_descends g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy (fun z => χ z.2) (hχ.continuous.comp continuous_snd) hper
  have hrep (z : UnitAddTorus (Fin 2)) : H z=
      factorPeriodicU (Real.pi/g.initial.Ly) (circleFactorRepresentative g (z 1)-g.initial.Ly/2) := by
    have hh := hH (torusRectangleRepresentative g.initial.Lx g.initial.Ly z)
    rw [normalizedTorusPoint_representative _ _ g.initial.hLx g.initial.hLy] at hh
    exact hh
  let C := factorGaussianConstant Cd ηmax
  have hC : 0<C := factorGaussianConstant_positive Cd ηmax hCd
  obtain ⟨hgen,hquad⟩ := centeredFactorTest_generator_bounds Cd ηmax hCd hη hb
  have hm := S.actual_factor_exponential_nonincrease hg L χ hχ H hH C ηmax l₀ 0 t
    hC hl ⟨le_rfl,g.positive_T.le⟩ ht ht.1 hgen hquad
  have hstart := gaussian_mixture_initial_bound g.initial.Lx g.initial.Ly ε l₀
    g.initial.hLy hε hl hεsmall μ₀ hi₀ H hH
  rw [← hinit,← S.torusLawReal_initial_eq hg L] at hstart
  rw [factorRiccati_initial C ηmax l₀ hl] at hm
  have hbound := hm.trans hstart.2
  have hi := (S.actual_exponentialPartial_moment_tendsto hg L H (factorRiccati C ηmax l₀ t) t 0).1
  simp_rw [hrep] at hi hbound
  have hy : Measurable (fun z : UnitAddTorus (Fin 2) =>
      circleFactorRepresentative g (z 1)-g.initial.Ly/2) :=
    (torusRectangleRepresentative_measurable g.initial.Lx g.initial.Ly).snd.sub_const _
  exact periodic_riccati_gaussian_moment_bound _ _ (Real.pi/g.initial.Ly) C ηmax l₀ g.T t _
    (div_pos Real.pi_pos g.initial.hLy) hC hl ht hy.aestronglyMeasurable
    (ae_of_all _ (fun z => centeredFactorTest_domain _ _ g.initial.hLy
      (torusRectangleRepresentative_mem (g:=g) z).2)) hi hbound

/-- Uniform estimates for law slices transfer to the occupation density
of the SAME constructed curve. This does not assume slice densities. -/
theorem continuous_density_budget_of_law_slices (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) (K : ℝ)
    (hbound : ∀ t∈Icc 0 g.T,
      (∫ z, quotientBorelField g.initial.Lx g.initial.Ly F (t,z)
        ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤K) :
    Integrable (fun w => L.density w*F w) S.occupationBase ∧
    (∫ w, L.density w*F w ∂S.occupationBase)≤g.T*K := by
  have hi := S.continuous_quotient_law_integrable hg L F hF
  have hid := (S.quotientField_integrable_iff hg L F hF.measurable).mp hi
  refine ⟨hid,?_⟩
  rw [← S.quotientField_timeLaw_integral hg L F hF.measurable hid]
  have hb : ∀ᵐ t ∂compactTimeMeasure g.T,
      (∫ z, quotientBorelField g.initial.Lx g.initial.Ly F (t,z)
        ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤K := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hbound t ht
  have hit : Integrable (fun t => ∫ z, quotientBorelField g.initial.Lx g.initial.Ly F (t,z)
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))) (compactTimeMeasure g.T) :=
    hi.integral_compProd
  have hh := integral_mono_ae hit (integrable_const K) hb
  have he : (∫ t : ℝ, K ∂compactTimeMeasure g.T)=g.T*K := by
    simp [compactTimeMeasure,integral_const,Measure.real,Real.volume_Icc,g.positive_T.le]
  rw [he] at hh
  exact hh

/-- The Gaussian estimate is now a bound on the actual occupation density,
ready for the unbounded coefficient/conditional-moment budgets. -/
theorem actual_gaussian_density_budget (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (Cd ηmax ε l₀ : ℝ)
    (hCd : 0≤Cd) (hε : 0≤ε) (hl : 0<l₀) (hεsmall : 8*l₀*ε≤1)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*l₀*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (hη : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly, g.timeEta (t,y)≤ηmax)
    (hb : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly,
      (y-g.initial.Ly/2)*g.timeDrift (t,y)≤Cd*(1+(y-g.initial.Ly/2)^2))
    (hinit : (g.initialTorusLaw : Measure (UnitAddTorus (Fin 2)))=
      gaussianMollifiedTorusLaw g.initial.Lx g.initial.Ly ε μ₀) :
    let κ := (2/Real.pi)^2*factorRiccati (factorGaussianConstant Cd ηmax) ηmax l₀ g.T
    let F := fun w : ℝ × (ℝ × ℝ) => Real.exp (κ*(w.2.2-g.initial.Ly/2)^2)
    Integrable (fun w => L.density w*F w) S.occupationBase ∧
    (∫ w, L.density w*F w ∂S.occupationBase)≤
      g.T*(Real.exp l₀*(∫ z, Real.exp (2*l₀*z.2^2) ∂(μ₀ : Measure (ℝ × ℝ)))*
        ((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ)))) := by
  dsimp only
  apply S.continuous_density_budget_of_law_slices hg L _ (by fun_prop)
  intro t ht
  exact (S.actual_gaussian_general_initial hg L Cd ηmax ε l₀ hCd hε hl hεsmall μ₀ hi₀
    hη hb hinit t ht).2.2

end ClassicalSelectedFiniteDensitySequence
end
end LSV
