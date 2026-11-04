import LSV.ActualUniformGaussian
import LSV.Classical.ActualGaussianBalance

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Primitive coefficient inequalities yield the two bounds needed by
the exponential test, with constants independent of the period. -/
theorem centeredFactorTest_generator_bounds
    (Cd ηmax : ℝ) (hCd : 0≤Cd)
    (hη : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly, g.timeEta (t,y)≤ηmax)
    (hb : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly,
      (y-g.initial.Ly/2)*g.timeDrift (t,y)≤Cd*(1+(y-g.initial.Ly/2)^2)) :
    (∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly,
      (g.timeEta (t,y))^2*deriv (deriv (centeredFactorTest g.initial.Ly)) y/2+
        g.timeDrift (t,y)*deriv (centeredFactorTest g.initial.Ly) y≤
          factorGaussianConstant Cd ηmax*centeredFactorTest g.initial.Ly y) ∧
    (∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly,
      (g.timeEta (t,y))^2*(deriv (centeredFactorTest g.initial.Ly) y)^2≤
        4*ηmax^2*centeredFactorTest g.initial.Ly y) := by
  have hω := div_pos Real.pi_pos g.initial.hLy
  obtain ⟨h₁,h₂⟩ := centeredFactorTest_derivatives g.initial.Ly g.initial.hLy
  have hall (t : ℝ) (ht : t∈Icc 0 g.T) (y : ℝ) (hy : y∈Icc 0 g.initial.Ly) :=
    factorPeriodicU_generator_bounds (Real.pi/g.initial.Ly) (y-g.initial.Ly/2)
      (g.timeDrift (t,y)) (g.timeEta (t,y)) ηmax _
      (show 0≤g.timeEta (t,y) from ((g.coeff t).peta y).le) (hη t ht y hy)
      (factorPeriodicU_drift_uniform _ _ _ Cd hω
        (centeredFactorTest_domain _ _ g.initial.hLy hy) hCd (hb t ht y hy))
  constructor
  · intro t ht y hy
    rw [h₂,h₁]
    have hbound := (hall t ht y hy).1
    dsimp [factorGaussianConstant,centeredFactorTest]
    nlinarith [factorPeriodicU_positive (Real.pi/g.initial.Ly) (y-g.initial.Ly/2)]
  · intro t ht y hy
    rw [h₁]
    exact (hall t ht y hy).2

/-- Gaussian estimate for the actual Fourier-constructed torus law.
The test, its evolution, both generator bounds and the initial integral
are all proved internally. Only primitive coefficient bounds and the
explicit Gaussian initial-law identity remain as construction data. -/
theorem actual_centered_gaussian_moment (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (Cd ηmax x₀ y₀ ε : ℝ)
    (hCd : 0≤Cd) (hε : 0≤ε) (hεmax : ε≤1/4)
    (hη : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly, g.timeEta (t,y)≤ηmax)
    (hb : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly,
      (y-g.initial.Ly/2)*g.timeDrift (t,y)≤Cd*(1+(y-g.initial.Ly/2)^2))
    (hinit : (g.initialTorusLaw : Measure (UnitAddTorus (Fin 2)))=
      Measure.map (fun z : ℝ × ℝ => normalizedTorusPoint g.initial.Lx g.initial.Ly
        (x₀+g.initial.Lx/2+Real.sqrt ε*z.1,y₀+g.initial.Ly/2+Real.sqrt ε*z.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)))
    (t : ℝ) (ht : t∈Icc 0 g.T) :
    let κ := (2/Real.pi)^2*factorRiccati (factorGaussianConstant Cd ηmax) ηmax (1/2) g.T
    let y := fun z : UnitAddTorus (Fin 2) => circleFactorRepresentative g (z 1)-g.initial.Ly/2
    0<κ ∧ Integrable (fun z => Real.exp (κ*(y z)^2))
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∧
    (∫ z, Real.exp (κ*(y z)^2) ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤
      Real.exp (1/2+y₀^2)*((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ))) := by
  let χ := centeredFactorTest g.initial.Ly
  have hχ := centeredFactorTest_smooth g.initial.Ly
  have hper : PeriodicXY (fun z : ℝ × ℝ => χ z.2) g.initial.Lx g.initial.Ly := by
    exact ⟨fun _ _ => rfl,fun _ => centeredFactorTest_periodic _ g.initial.hLy⟩
  obtain ⟨H,hH⟩ := periodic_test_descends g.initial.Lx g.initial.Ly
    g.initial.hLx g.initial.hLy (fun z => χ z.2) (hχ.continuous.comp continuous_snd) hper
  have hrep (z : UnitAddTorus (Fin 2)) : H z=
      factorPeriodicU (Real.pi/g.initial.Ly) (circleFactorRepresentative g (z 1)-g.initial.Ly/2) := by
    have hh := hH (torusRectangleRepresentative g.initial.Lx g.initial.Ly z)
    rw [normalizedTorusPoint_representative _ _ g.initial.hLx g.initial.hLy] at hh
    exact hh
  let C := factorGaussianConstant Cd ηmax
  have hC : 0<C := factorGaussianConstant_positive Cd ηmax hCd
  have hl : (0:ℝ)<1/2 := by norm_num
  obtain ⟨hgen,hquad⟩ := centeredFactorTest_generator_bounds Cd ηmax hCd hη hb
  have hm := S.actual_factor_exponential_nonincrease hg L χ hχ H hH C ηmax (1/2) 0 t
    hC hl ⟨le_rfl,g.positive_T.le⟩ ht ht.1 hgen hquad
  have hstart := shifted_torus_gaussian_initial_bound g.initial.Lx g.initial.Ly x₀ y₀ ε
    hε hεmax g.initial.hLy H hH
  dsimp only at hstart
  rw [← hinit,← S.torusLawReal_initial_eq hg L] at hstart
  rw [factorRiccati_initial C ηmax (1/2) hl] at hm
  have hbound : (∫ z, Real.exp (factorRiccati C ηmax (1/2) t*H z)
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤
      Real.exp (1/2+y₀^2)*((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ))) := by
    exact hm.trans (by simpa only [one_div_mul_eq_div] using hstart.2)
  have hi := (S.actual_exponentialPartial_moment_tendsto hg L H
    (factorRiccati C ηmax (1/2) t) t 0).1
  simp_rw [hrep] at hi hbound
  have hy : Measurable (fun z : UnitAddTorus (Fin 2) =>
      circleFactorRepresentative g (z 1)-g.initial.Ly/2) :=
    (torusRectangleRepresentative_measurable g.initial.Lx g.initial.Ly).snd.sub_const _
  exact periodic_riccati_gaussian_moment_bound _ _ (Real.pi/g.initial.Ly) C ηmax (1/2) g.T t _
    (div_pos Real.pi_pos g.initial.hLy) hC hl ht hy.aestronglyMeasurable
    (ae_of_all _ (fun z => centeredFactorTest_domain _ _ g.initial.hLy
      (torusRectangleRepresentative_mem (g:=g) z).2)) hi hbound

/-- Every Borel weight with a Gaussian envelope inherits the actual
moment bound. The Gaussian estimate is a conclusion, not an input. -/
theorem actual_centered_weight_budget (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (Cd ηmax x₀ y₀ ε : ℝ)
    (hCd : 0≤Cd) (hε : 0≤ε) (hεmax : ε≤1/4)
    (hη : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly, g.timeEta (t,y)≤ηmax)
    (hb : ∀ t∈Icc 0 g.T, ∀ y∈Icc 0 g.initial.Ly,
      (y-g.initial.Ly/2)*g.timeDrift (t,y)≤Cd*(1+(y-g.initial.Ly/2)^2))
    (hinit : (g.initialTorusLaw : Measure (UnitAddTorus (Fin 2)))=
      Measure.map (fun z : ℝ × ℝ => normalizedTorusPoint g.initial.Lx g.initial.Ly
        (x₀+g.initial.Lx/2+Real.sqrt ε*z.1,y₀+g.initial.Ly/2+Real.sqrt ε*z.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)))
    (t : ℝ) (ht : t∈Icc 0 g.T) (W : UnitAddTorus (Fin 2) → ℝ)
    (hW : Measurable W) (A β : ℝ) (hA : 0≤A)
    (hβ : β≤(2/Real.pi)^2*factorRiccati (factorGaussianConstant Cd ηmax) ηmax (1/2) g.T)
    (hw : ∀ z, |W z|≤A*Real.exp (β*(circleFactorRepresentative g (z 1)-g.initial.Ly/2)^2)) :
    Integrable W (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∧
    (∫ z, |W z| ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤
      A*(Real.exp (1/2+y₀^2)*((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ)))) := by
  obtain ⟨_,hi,hbound⟩ := S.actual_centered_gaussian_moment hg L Cd ηmax x₀ y₀ ε
    hCd hε hεmax hη hb hinit t ht
  have hd (z : UnitAddTorus (Fin 2)) : |W z|≤A*Real.exp
      ((2/Real.pi)^2*factorRiccati (factorGaussianConstant Cd ηmax) ηmax (1/2) g.T*
        (circleFactorRepresentative g (z 1)-g.initial.Ly/2)^2) :=
    (hw z).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ (sq_nonneg _))) hA)
  have hiW : Integrable W (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) :=
    (hi.const_mul A).mono' hW.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using ae_of_all _ hd)
  refine ⟨hiW,?_⟩
  have hh := integral_mono_ae hiW.abs (hi.const_mul A) (ae_of_all _ hd)
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hbound hA)

end ClassicalSelectedFiniteDensitySequence
end
end LSV
