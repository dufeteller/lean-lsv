import LSV.ScalarWeakConstruction
import LSV.OriginalGaussianInitialAssembly

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Concrete primitive data for the scalar weak construction. The coefficient
and initial marginal are exactly those of the original approximation, after
the same translation to rectangle coordinates. No solution is supplied. -/
def scalarWeakInput (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    SmoothPeriodicScalarInput := by
  let f := extendedFactorDiffusion d.T d.amin d.a
  have hm : Measurable f := extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable
  have hab := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
  have hi : LocallyIntegrable f volume := factorGrowth_locallyIntegrable f hm
    (bounded_factor_growth f d.amax (d.amin_pos.le.trans d.amin_le_amax) (fun z => by
      rw [abs_of_pos (d.amin_pos.trans_le (hab z).1)]
      exact (hab z).2))
  have hs : ContDiff ℝ ∞ (originalLocalVarianceApproximation d.T d.amin n d.a) :=
    joinedCoefficientApproximation_smooth n f d.amin hi
  let r0 := d.initialData n lam hlam μ₀
  exact {
    T := d.T
    hT := hT
    L := 2*driftTorusRadius n
    hL := mul_pos (by norm_num) (driftTorusRadius_pos n)
    a := fun z => originalLocalVarianceApproximation d.T d.amin n d.a
      (z.1,z.2-driftTorusRadius n)
    smooth_a := hs.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
    positive_a := fun z => d.amin_pos.trans_le
      (joinedCoefficientApproximation_bounds n f hm d.amin d.amax d.amin
        ⟨le_rfl,d.amin_le_amax⟩ hab z.1 (z.2-driftTorusRadius n)).1
    periodic_a := by
      intro t y
      change originalLocalVarianceApproximation d.T d.amin n d.a
        (t,y+2*driftTorusRadius n-driftTorusRadius n)=_
      rw [show y+2*driftTorusRadius n-driftTorusRadius n=
        (y-driftTorusRadius n)+2*driftTorusRadius n by ring]
      exact joinedCoefficientApproximation_periodic n f d.amin t (y-driftTorusRadius n)
    r := r0.q
    smooth_r := r0.smooth_q
    positive_r := r0.q_pos
    periodic_r := periodic_marginal r0.p r0.Lx r0.Ly r0.per_p.1
    mass_r := d.initialData_mass n lam hlam μ₀ }

/-- Check the exact coefficient and datum, not merely qualitative bounds. -/
theorem scalarWeakInput_identification (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    (d.scalarWeakInput hT n lam hlam μ₀).a=
      (fun z => originalLocalVarianceApproximation d.T d.amin n d.a (z.1,z.2-driftTorusRadius n)) ∧
    (d.scalarWeakInput hT n lam hlam μ₀).r=
      gaussianInitialMarginal (2*driftTorusRadius n) (initialGaussianVariance n lam) μ₀ := by
  refine ⟨rfl,?_⟩
  exact d.initialData_marginal n lam hlam μ₀

/-- Actual weak scalar existence for each approximation, with the explicit
Gaussian initial marginal. Positivity and smoothness of the future q_n are
not asserted: they still have to be proved from this weak solution. -/
theorem exists_original_weak_scalar_curve (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    ∃ ν : ℝ → ProbabilityMeasure UnitAddCircle,
      Continuous ν ∧
      (∀ h : C(UnitAddCircle,ℝ), (∫ z, h z ∂(ν 0 : Measure UnitAddCircle))=
        ∫ y in Icc 0 (2*driftTorusRadius n),
          gaussianInitialMarginal (2*driftTorusRadius n) (initialGaussianVariance n lam) μ₀ y*
            h ((y/(2*driftTorusRadius n) : ℝ) : UnitAddCircle)) ∧
      ∀ h : C(UnitAddCircle,ℝ),
      ContDiff ℝ ∞ (fun y : ℝ => h ((y/(2*driftTorusRadius n) : ℝ) : UnitAddCircle)) →
      ∀ β β' : ℝ → ℝ, ∀ K : NNReal, LipschitzWith K β → Continuous β' →
      (∀ t, HasDerivAt β (β' t) t) → β d.T=0 →
      (∫ t, ∫ z, β' t*h z ∂(ν t : Measure UnitAddCircle) ∂compactTimeMeasure d.T)+
      (∫ t, ∫ z, β t*(d.scalarWeakInput hT n lam hlam μ₀).generator
        (fun y => h ((y/(2*driftTorusRadius n) : ℝ) : UnitAddCircle)) (t,z)
        ∂(ν t : Measure UnitAddCircle) ∂compactTimeMeasure d.T)+
      β 0*(∫ z, h z ∂(ν 0 : Measure UnitAddCircle))=0 := by
  let I := d.scalarWeakInput hT n lam hlam μ₀
  obtain ⟨ν,hν,hinit,heq⟩ := I.exists_weak_scalar_curve
  refine ⟨ν,hν,?_,heq⟩
  intro h
  rw [hinit,I.auxiliary_initial_factor_integral h]
  change (∫ y in Icc 0 (2*driftTorusRadius n), I.r y*h ((y/(2*driftTorusRadius n) : ℝ) : UnitAddCircle))=_
  rw [(d.scalarWeakInput_identification hT n lam hlam μ₀).2]

end OriginalLSVCoefficientValues
end
end LSV
