import LSV.ActualUniformGaussian

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Gaussian mollification and projection of an arbitrary initial law.
The translations only identify centered rectangles with the [0,L] convention. -/
def gaussianMollifiedTorusLaw (Lx Ly ε : ℝ) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    Measure (UnitAddTorus (Fin 2)) :=
  Measure.map (fun w : (ℝ × ℝ) × (ℝ × ℝ) => normalizedTorusPoint Lx Ly
    (w.1.1+Lx/2+Real.sqrt ε*w.2.1,w.1.2+Ly/2+Real.sqrt ε*w.2.2))
    ((μ₀ : Measure (ℝ × ℝ)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))

/-- Only the original Gaussian moment of the initial factor is used.
The smoothing scale may always be chosen to satisfy 8*lambda0*epsilon<=1;
this is a choice of approximation, not an extra assumption on the model. -/
theorem gaussian_mixture_initial_bound
    (Lx Ly ε l₀ : ℝ) (hLy : 0<Ly) (hε : 0≤ε) (hl : 0<l₀) (hεsmall : 8*l₀*ε≤1)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*l₀*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (H : C(UnitAddTorus (Fin 2),ℝ))
    (hH : ∀ z : ℝ × ℝ, H (normalizedTorusPoint Lx Ly z)=centeredFactorTest Ly z.2) :
    Integrable (fun z => Real.exp (l₀*H z)) (gaussianMollifiedTorusLaw Lx Ly ε μ₀) ∧
    (∫ z, Real.exp (l₀*H z) ∂gaussianMollifiedTorusLaw Lx Ly ε μ₀)≤
      Real.exp l₀*(∫ z, Real.exp (2*l₀*z.2^2) ∂(μ₀ : Measure (ℝ × ℝ)))*
        ((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ))) := by
  let P := fun w : (ℝ × ℝ) × (ℝ × ℝ) => normalizedTorusPoint Lx Ly
    (w.1.1+Lx/2+Real.sqrt ε*w.2.1,w.1.2+Ly/2+Real.sqrt ε*w.2.2)
  have hP : Continuous P := (normalizedTorusPoint_continuous Lx Ly).comp (by fun_prop)
  have hE : Continuous (fun z => Real.exp (l₀*H z)) := by fun_prop
  have hb (w : (ℝ × ℝ) × (ℝ × ℝ)) : Real.exp (l₀*H (P w))≤
      (Real.exp l₀*Real.exp (2*l₀*w.1.2^2))*Real.exp (w.2.2^2/4) := by
    have hu := factorPeriodicU_upper (Real.pi/Ly) (w.1.2+Real.sqrt ε*w.2.2) (div_pos Real.pi_pos hLy)
    have hexp : l₀*H (P w)≤l₀+2*l₀*w.1.2^2+w.2.2^2/4 := by
      dsimp [P]
      rw [hH]
      dsimp [centeredFactorTest]
      rw [show w.1.2+Ly/2+Real.sqrt ε*w.2.2-Ly/2=w.1.2+Real.sqrt ε*w.2.2 by ring]
      have hs : (Real.sqrt ε*w.2.2)^2=ε*w.2.2^2 := by rw [mul_pow,Real.sq_sqrt hε]
      have hsum : (w.1.2+Real.sqrt ε*w.2.2)^2≤2*w.1.2^2+2*ε*w.2.2^2 := by
        nlinarith [sq_nonneg (w.1.2-Real.sqrt ε*w.2.2)]
      have hscale := mul_le_mul_of_nonneg_left hsum hl.le
      have hsmall := mul_le_mul_of_nonneg_right hεsmall (sq_nonneg w.2.2)
      nlinarith [mul_le_mul_of_nonneg_left hu hl.le]
    simpa only [Real.exp_add] using Real.exp_le_exp.mpr hexp
  have hiNoise := standard_gaussian_quarter_square.1.comp_snd (gaussianReal 0 1)
  have hiMajor := (hi₀.const_mul (Real.exp l₀)).mul_prod hiNoise
  have hi : Integrable (fun w => Real.exp (l₀*H (P w)))
      ((μ₀ : Measure (ℝ × ℝ)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    apply hiMajor.mono' (hE.comp hP).aestronglyMeasurable
    exact ae_of_all _ (fun w => by simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hb w)
  constructor
  · exact (integrable_map_measure hE.aestronglyMeasurable hP.measurable.aemeasurable).mpr hi
  · change (∫ z, Real.exp (l₀*H z) ∂Measure.map P _)≤_
    rw [integral_map_of_stronglyMeasurable hP.measurable hE.stronglyMeasurable]
    have hh := integral_mono_ae hi hiMajor (ae_of_all _ hb)
    rw [integral_prod_mul (fun z : ℝ × ℝ => Real.exp l₀*Real.exp (2*l₀*z.2^2))
      (fun z : ℝ × ℝ => Real.exp (z.2^2/4)),integral_const_mul,
      integral_fun_snd (fun y : ℝ => Real.exp (y^2/4)),standard_gaussian_quarter_square.2] at hh
    simpa using hh

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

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

end SelectedFiniteDensitySequence
end
end LSV
