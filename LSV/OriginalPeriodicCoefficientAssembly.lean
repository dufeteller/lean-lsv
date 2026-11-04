import LSV.OriginalPriceDependentConvergence
import LSV.OriginalFactorDiffusionAssembly
import LSV.FiniteEntropyParametrization

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The original coefficient VALUES and their primitive bounds suffice
to build the smooth periodic coefficient object. Spatial weak derivative
hypotheses are deliberately not fields here: they are used separately in
the already proved derivative budgets. No density, scalar solution or
approximation estimate occurs in this input. Variance is normalized. -/
structure OriginalLSVCoefficientValues where
  T : ℝ
  a : ℝ × ℝ → ℝ
  b : ℝ × ℝ → ℝ
  eta : ℝ × ℝ → ℝ
  ell : CoefficientSpace → ℝ
  rho : CoefficientSpace → ℝ
  amin : ℝ
  amax : ℝ
  etaMax : ℝ
  rhoStar : ℝ
  Cd : ℝ
  amin_pos : 0 < amin
  amin_le_amax : amin ≤ amax
  etaMax_pos : 0 < etaMax
  rhoStar_nonneg : 0 ≤ rhoStar
  rhoStar_lt_one : rhoStar < 1
  Cd_nonneg : 0 ≤ Cd
  a_measurable : Measurable a
  b_measurable : Measurable b
  eta_measurable : Measurable eta
  ell_measurable : Measurable ell
  rho_measurable : Measurable rho
  a_bounds : ∀ t ∈ Icc 0 T, ∀ x, amin ≤ a (t,x) ∧ a (t,x) ≤ amax
  eta_bounds : ∀ t ∈ Icc 0 T, ∀ y, 0 < eta (t,y) ∧ eta (t,y) ≤ etaMax
  rho_bound : ∀ t ∈ Icc 0 T, ∀ x y, |rho (t,(x,y))| ≤ rhoStar
  b_growth : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc 0 T, ∀ y, |b (t,y)| ≤ C*Real.exp (e*y^2)
  b_one_sided : ∀ t ∈ Icc 0 T, ∀ y, y*b (t,y) ≤ Cd*(1+y^2)
  eta_inverse_growth : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc 0 T, ∀ y, |(eta (t,y))⁻¹| ≤ C*Real.exp (e*y^2)
  ell_subquadratic : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc 0 T, ∀ x y, |ell (t,(x,y))| ≤ C+e*y^2

namespace OriginalLSVCoefficientValues

/-- The five approximations on one and the same torus, at a frozen time,
in the exact coefficient type used by the finite Fourier construction. -/
def periodicCoefficients (d : OriginalLSVCoefficientValues) (n : ℕ) (t : ℝ) :
    PeriodicLSVCoefficients := by
  let a0 := extendedFactorDiffusion d.T d.amin d.a
  have ham : Measurable a0 := extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable
  have hab : ∀ z, d.amin ≤ a0 z ∧ a0 z ≤ d.amax :=
    local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
  have hag : FactorSubGaussianGrowth a0 := bounded_factor_growth a0 d.amax
    (d.amin_pos.le.trans d.amin_le_amax) (fun z => by
      rw [abs_of_pos (d.amin_pos.trans_le (hab z).1)]
      exact (hab z).2)
  have has := joinedCoefficientApproximation_smooth n a0 d.amin (factorGrowth_locallyIntegrable a0 ham hag)
  have he := originalDiffusionApproximation_properties d.T d.etaMax d.etaMax_pos d.eta d.eta_measurable
    d.eta_bounds d.eta_inverse_growth
  have hb := originalDriftApproximation_properties d.T d.b d.b_measurable d.b_growth
    d.Cd d.Cd_nonneg d.b_one_sided
  have hvs := (originalVarianceApproximation_two_sided_growth d.T d.ell d.ell_measurable d.ell_subquadratic).1
  let rho0 := extendedSpaceTimeCoefficient d.T d.rho
  have hrm : Measurable rho0 := extendedSpaceTimeCoefficient_measurable d.T d.rho d.rho_measurable
  have hrb : ∀ z, |rho0 z| ≤ d.rhoStar :=
    extendedSpaceTimeCoefficient_bounded d.T d.rho d.rhoStar d.rhoStar_nonneg d.rho_bound
  have hrg : CoefficientSubGaussianGrowth rho0 := by
    intro e he
    refine ⟨d.rhoStar,d.rhoStar_nonneg,?_⟩
    intro z
    exact (hrb z).trans (le_mul_of_one_le_right d.rhoStar_nonneg
      (Real.one_le_exp_iff.mpr (by positivity)))
  have hrs := periodicSpaceTimeCoefficient_smooth n rho0 (coefficientGrowth_locallyIntegrable rho0 hrm hrg)
  exact {
    Lx := 2*driftTorusRadius n
    Ly := 2*driftTorusRadius n
    hLx := mul_pos (by norm_num) (driftTorusRadius_pos n)
    hLy := mul_pos (by norm_num) (driftTorusRadius_pos n)
    V := fun w => originalVarianceApproximation d.T n d.ell (t,w)
    rho := fun w => originalCorrelationApproximation d.T n d.rho (t,w)
    a := fun x => originalLocalVarianceApproximation d.T d.amin n d.a (t,x)
    eta := fun y => originalDiffusionApproximation d.T d.etaMax n d.eta (t,y)
    b := fun y => originalDriftApproximation d.T n d.b (t,y)
    sV := (hvs n).comp (contDiff_const.prodMk contDiff_id)
    srho := hrs.comp (contDiff_const.prodMk contDiff_id)
    sa := has.comp (contDiff_const.prodMk contDiff_id)
    seta := (he.1 n).comp (contDiff_const.prodMk contDiff_id)
    sb := (hb.1 n).comp (contDiff_const.prodMk contDiff_id)
    pV := fun w => Real.exp_pos _
    pa := fun x => d.amin_pos.trans_le
      (joinedCoefficientApproximation_bounds n a0 ham d.amin d.amax d.amin
        ⟨le_rfl,d.amin_le_amax⟩ hab t x).1
    peta := fun y => (he.2.2.1 n (t,y)).1
    per_V := ⟨fun y => (originalVarianceApproximation_periodic d.T d.ell n).1 t y,
      fun x => (originalVarianceApproximation_periodic d.T d.ell n).2 t x⟩
    per_rho := ⟨fun y => periodicSpaceTimeCoefficient_periodic_x n rho0 t y,
      fun x => periodicSpaceTimeCoefficient_periodic_y n rho0 t x⟩
    per_a := joinedCoefficientApproximation_periodic n a0 d.amin t
    per_eta := he.2.1 n t
    per_b := hb.2.1 n t }

theorem periodicCoefficients_identification (d : OriginalLSVCoefficientValues) (n : ℕ) (t : ℝ) :
    (d.periodicCoefficients n t).Lx=2*driftTorusRadius n ∧
    (d.periodicCoefficients n t).Ly=2*driftTorusRadius n ∧
    (d.periodicCoefficients n t).a=(fun x => originalLocalVarianceApproximation d.T d.amin n d.a (t,x)) ∧
    (d.periodicCoefficients n t).eta=(fun y => originalDiffusionApproximation d.T d.etaMax n d.eta (t,y)) ∧
    (d.periodicCoefficients n t).b=(fun y => originalDriftApproximation d.T n d.b (t,y)) ∧
    (d.periodicCoefficients n t).V=(fun w => originalVarianceApproximation d.T n d.ell (t,w)) ∧
    (d.periodicCoefficients n t).rho=(fun w => originalCorrelationApproximation d.T n d.rho (t,w)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The strict elliptic correlation margin is independent of n and t. -/
theorem periodicCoefficients_correlation (d : OriginalLSVCoefficientValues) :
    0 < 1-d.rhoStar ∧ ∀ n t w, |(d.periodicCoefficients n t).rho w| ≤ d.rhoStar := by
  refine ⟨sub_pos.mpr d.rhoStar_lt_one,?_⟩
  intro n t w
  exact periodicSpaceTimeCoefficient_bounded (extendedSpaceTimeCoefficient d.T d.rho)
    (extendedSpaceTimeCoefficient_measurable d.T d.rho d.rho_measurable) d.rhoStar
    (extendedSpaceTimeCoefficient_bounded d.T d.rho d.rhoStar d.rhoStar_nonneg d.rho_bound) n (t,w)

theorem periodicCoefficients_positive_lower_bounds (d : OriginalLSVCoefficientValues) (n : ℕ) :
    ∃ cEta cV : ℝ, 0 < cEta ∧ 0 < cV ∧ ∀ t,
      (∀ y, cEta ≤ (d.periodicCoefficients n t).eta y) ∧
      (∀ w, cV ≤ (d.periodicCoefficients n t).V w) := by
  obtain ⟨cEta,hEta,hbEta⟩ := originalDiffusionApproximation_fixed_positive_lower_bound
    d.T d.etaMax d.etaMax_pos d.eta d.eta_measurable d.eta_bounds d.eta_inverse_growth n
  obtain ⟨cV,C,hV,hbV⟩ := originalVarianceApproximation_fixed_bounds d.T d.ell
    d.ell_measurable d.ell_subquadratic n
  exact ⟨cEta,cV,hEta,hV,fun t => ⟨hbEta t,fun w => (hbV (t,w)).1⟩⟩

end OriginalLSVCoefficientValues
end
end LSV
