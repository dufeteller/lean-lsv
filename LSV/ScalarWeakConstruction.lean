import LSV.ActualFactorLawWeakEquation
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Primitive smooth periodic scalar data. No scalar solution is a field. -/
structure SmoothPeriodicScalarInput where
  T : ℝ
  hT : 0<T
  L : ℝ
  hL : 0<L
  a : ℝ × ℝ → ℝ
  smooth_a : ContDiff ℝ ∞ a
  positive_a : ∀ z, 0<a z
  periodic_a : ∀ t, Function.Periodic (fun y => a (t,y)) L
  r : ℝ → ℝ
  smooth_r : ContDiff ℝ ∞ r
  positive_r : ∀ y, 0<r y
  periodic_r : Function.Periodic r L
  mass_r : (∫ y in Icc 0 L, r y)=1

namespace SmoothPeriodicScalarInput

/-- Embed the desired scalar operator in the factor coordinate. The auxiliary
price coefficient, variance and price marginal are all identically one. -/
def auxiliaryCoefficients (d : SmoothPeriodicScalarInput) (t : ℝ) : PeriodicLSVCoefficients where
  Lx := 1
  Ly := d.L
  hLx := zero_lt_one
  hLy := d.hL
  a := fun _ => 1
  V := fun _ => 1
  rho := fun _ => 0
  eta := fun y => Real.sqrt (d.a (t,y))
  b := fun y => -d.a (t,y)/2
  sa := contDiff_const
  sV := contDiff_const
  srho := contDiff_const
  seta := (d.smooth_a.comp (contDiff_const.prodMk contDiff_id)).sqrt
    (fun y => (d.positive_a (t,y)).ne')
  sb := (d.smooth_a.comp (contDiff_const.prodMk contDiff_id)).neg.div_const 2
  pa := fun _ => zero_lt_one
  pV := fun _ => zero_lt_one
  peta := fun y => Real.sqrt_pos.mpr (d.positive_a (t,y))
  per_a := fun _ => rfl
  per_V := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  per_rho := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  per_eta := fun y => congrArg Real.sqrt (d.periodic_a t y)
  per_b := fun y => congrArg (fun u : ℝ => -u/2) (d.periodic_a t y)

def auxiliaryInitial (d : SmoothPeriodicScalarInput) : TorusLSVData where
  Lx := 1
  Ly := d.L
  hLx := zero_lt_one
  hLy := d.hL
  p := fun z => d.r z.2
  V := (d.auxiliaryCoefficients 0).V
  rho := (d.auxiliaryCoefficients 0).rho
  a := (d.auxiliaryCoefficients 0).a
  eta := (d.auxiliaryCoefficients 0).eta
  b := (d.auxiliaryCoefficients 0).b
  sp := d.smooth_r.comp contDiff_snd
  sV := (d.auxiliaryCoefficients 0).sV
  srho := (d.auxiliaryCoefficients 0).srho
  sa := (d.auxiliaryCoefficients 0).sa
  seta := (d.auxiliaryCoefficients 0).seta
  sb := (d.auxiliaryCoefficients 0).sb
  pp := fun z => d.positive_r z.2
  pV := (d.auxiliaryCoefficients 0).pV
  pa := (d.auxiliaryCoefficients 0).pa
  peta := (d.auxiliaryCoefficients 0).peta
  per_p := ⟨fun _ _ => rfl,fun _ y => d.periodic_r y⟩
  per_V := (d.auxiliaryCoefficients 0).per_V
  per_rho := (d.auxiliaryCoefficients 0).per_rho
  per_a := (d.auxiliaryCoefficients 0).per_a
  per_eta := (d.auxiliaryCoefficients 0).per_eta
  per_b := (d.auxiliaryCoefficients 0).per_b

/-- This scalar curve is explicit and stationary. In particular the use of
fixed-torus LSV existence below does not assume the desired scalar solution. -/
def auxiliaryCurve (d : SmoothPeriodicScalarInput) : SmoothPeriodicScalarCurve where
  initial := d.auxiliaryInitial
  T := d.T
  positive_T := d.hT
  a := fun _ => 1
  q := fun _ => 1
  smooth_a := contDiff_const
  smooth_q := contDiff_const
  coeff := d.auxiliaryCoefficients
  coeffLx := fun _ => rfl
  coeffLy := fun _ => rfl
  coeff_a := fun _ => rfl
  positive_q := fun _ _ _ => zero_lt_one
  periodic_q := fun _ _ => rfl
  initial_mass := by
    change (∫ x in Icc (0:ℝ) 1, ∫ y in Icc 0 d.L, d.r y)=1
    simp only [d.mass_r]
    simp
  initial_q := by
    funext x
    change 1=(∫ y in Icc 0 d.L, d.r y)
    exact d.mass_r.symm
  scalar_pde := by
    intro t _ x
    have hz : partialY (fun _ : ℝ × ℝ => (1:ℝ))=(fun _ => 0) := by
      funext z; simp [partialY]
    simp only [one_mul]
    change partialX (fun _ : ℝ × ℝ => (1:ℝ)) (t,x)=
      scalarFluxKernel (fun _ => 1) (t,x)
    rw [scalarFluxKernel,hz]
    simp [partialX,partialY]
  rhoStar := 0
  rhoStar_lt_one := zero_lt_one
  correlation := fun _ _ _ => by norm_num [auxiliaryCoefficients]

theorem auxiliaryProfile (d : SmoothPeriodicScalarInput) : d.auxiliaryCurve.SmoothFactorTimeProfile := by
  refine ⟨contDiff_const,contDiff_const,?_,?_⟩
  · exact d.smooth_a.sqrt (fun z => (d.positive_a z).ne')
  · exact d.smooth_a.neg.div_const 2

/-- The desired scalar backward generator in physical coordinates. -/
def generator (d : SmoothPeriodicScalarInput) (χ : ℝ → ℝ) (w : ℝ × UnitAddCircle) : ℝ :=
  let y := d.L*(AddCircle.equivIco (1:ℝ) 0 w.2 : ℝ)
  d.a (w.1,y)/2*(deriv (deriv χ) y-deriv χ y)

theorem auxiliary_generator (d : SmoothPeriodicScalarInput) (χ : ℝ → ℝ) (w : ℝ × UnitAddCircle) :
    SelectedFiniteDensitySequence.scalarFactorGenerator d.auxiliaryCurve χ w=d.generator χ w := by
  change (Real.sqrt (d.a (w.1,d.L*(AddCircle.equivIco (1:ℝ) 0 w.2 : ℝ)) ))^2*_
    /2+(-d.a (w.1,d.L*(AddCircle.equivIco (1:ℝ) 0 w.2 : ℝ))/2)*_= _
  rw [Real.sq_sqrt (d.positive_a _).le]
  dsimp [generator,SelectedFiniteDensitySequence.circleFactorRepresentative,auxiliaryCurve,auxiliaryInitial]
  ring

/-- Explicit initial moment identity for the primitive scalar density r. -/
theorem auxiliary_initial_factor_integral (d : SmoothPeriodicScalarInput)
    (h : C(UnitAddCircle,ℝ)) :
    (∫ z, h z ∂(ProbabilityMeasure.map d.auxiliaryCurve.initialTorusLaw
      (fun z : UnitAddTorus (Fin 2) => z 1) : Measure UnitAddCircle))=
    ∫ y in Icc 0 d.L, d.r y*h ((y/d.L : ℝ) : UnitAddCircle) := by
  rw [show (ProbabilityMeasure.map d.auxiliaryCurve.initialTorusLaw
      (fun z : UnitAddTorus (Fin 2) => z 1) : Measure UnitAddCircle)=
      Measure.map (fun z : UnitAddTorus (Fin 2) => z 1)
        (d.auxiliaryCurve.initialTorusLaw : Measure (UnitAddTorus (Fin 2))) from rfl]
  rw [integral_map_of_stronglyMeasurable
    (show Measurable (fun z : UnitAddTorus (Fin 2) => z 1) from (continuous_apply 1).measurable)
    h.continuous.stronglyMeasurable]
  let F : C(UnitAddTorus (Fin 2),ℝ) := ⟨fun z => h (z 1),h.continuous.comp (continuous_apply 1)⟩
  change (∫ z, F z ∂(d.auxiliaryCurve.initialTorusLaw : Measure (UnitAddTorus (Fin 2))))=_
  rw [d.auxiliaryCurve.initialTorusLaw_integral F]
  change (∫ x in Icc (0:ℝ) 1, ∫ y in Icc 0 d.L,
    d.r y*h ((y/d.L : ℝ) : UnitAddCircle))=_
  simp

/-- A scalar probability curve is genuinely constructed from primitive smooth
periodic data. Its generator is a/2*(∂²-∂), and its initial law is the
projection of r(y) dy. Classical positivity and regularity remain separate. -/
theorem exists_weak_scalar_curve (d : SmoothPeriodicScalarInput) :
    ∃ ν : ℝ → ProbabilityMeasure UnitAddCircle,
      Continuous ν ∧
      ν 0=ProbabilityMeasure.map d.auxiliaryCurve.initialTorusLaw
        (fun z : UnitAddTorus (Fin 2) => z 1) ∧
      ∀ h : C(UnitAddCircle,ℝ),
      ContDiff ℝ ∞ (fun y : ℝ => h ((y/d.L : ℝ) : UnitAddCircle)) →
      ∀ β β' : ℝ → ℝ, ∀ K : NNReal, LipschitzWith K β → Continuous β' →
      (∀ t, HasDerivAt β (β' t) t) → β d.T=0 →
      (∫ t, ∫ z, β' t*h z ∂(ν t : Measure UnitAddCircle) ∂compactTimeMeasure d.T)+
      (∫ t, ∫ z, β t*d.generator (fun y => h ((y/d.L : ℝ) : UnitAddCircle)) (t,z)
        ∂(ν t : Measure UnitAddCircle) ∂compactTimeMeasure d.T)+
      β 0*(∫ z, h z ∂(ν 0 : Measure UnitAddCircle))=0 := by
  obtain ⟨S⟩ := d.auxiliaryCurve.selected_density_sequence_exists d.auxiliaryProfile
  obtain ⟨L⟩ := S.strong_density_limit_exists d.auxiliaryProfile
  refine ⟨S.torusFactorLaw d.auxiliaryProfile L,
    S.torusFactorLaw_continuous d.auxiliaryProfile L,
    S.torusFactorLaw_initial d.auxiliaryProfile L,?_⟩
  intro h hs β β' K hβ hβ' hd hT
  have he := S.actual_factor_law_weak_equation d.auxiliaryProfile L h hs β β' K hβ hβ' hd hT
  simp_rw [d.auxiliary_generator] at he
  exact he

end SmoothPeriodicScalarInput
end
end LSV
