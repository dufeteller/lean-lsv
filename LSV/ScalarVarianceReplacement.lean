import LSV.ScalarStrongExistence
import LSV.OriginalLocalVarianceStability
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A smooth scalar function has its actual classical derivative as weak
derivative, with all compact smooth tests. -/
theorem smooth_hasWeakScalarDerivative (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    HasWeakScalarDerivative f (deriv f) := by
  have hdf : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  refine ⟨hf.continuous.locallyIntegrable,hdf.continuous.locallyIntegrable,?_⟩
  intro β
  have hβ := β.property.1
  have hdβ : ContDiff ℝ ∞ (deriv (β : ℝ → ℝ)) := hβ.deriv'
  have hi1 : Integrable (f * deriv (β : ℝ → ℝ)) volume :=
    (hf.continuous.mul hdβ.continuous).integrable_of_hasCompactSupport
      (β.property.2.deriv.mul_left)
  have hi2 : Integrable (deriv f * (β : ℝ → ℝ)) volume :=
    (hdf.continuous.mul hβ.continuous).integrable_of_hasCompactSupport
      (β.property.2.mul_left)
  have hi0 : Integrable (f * (β : ℝ → ℝ)) volume :=
    (hf.continuous.mul hβ.continuous).integrable_of_hasCompactSupport
      (β.property.2.mul_left)
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hβ.differentiable (by simp) x).hasDerivAt) hi1 hi2 hi0
  linarith

/-- Price derivative as a joint space-time field. -/
def scalarSpatialDerivative (a : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ a z (0,1)

theorem scalarSpatialDerivative_smooth (a : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (scalarSpatialDerivative a) :=
  (ha.fderiv_right (by simp)).clm_apply contDiff_const

theorem scalarSpatialDerivative_eq_deriv (a : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (t x : ℝ) : scalarSpatialDerivative a (t,x)=deriv (fun s => a (t,s)) x := by
  have hd := (ha.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  simpa only [Function.comp_def,id_eq,scalarSpatialDerivative] using hd.deriv.symm

namespace OriginalLSVCoefficientValues

/-- Replace only the local scalar variance, keeping the time horizon and
all factor data definitionally unchanged. -/
def withScalarVariance (d : OriginalLSVCoefficientValues) (a' : ℝ × ℝ → ℝ)
    (ham : Measurable a')
    (hab : ∀ t∈Icc 0 d.T,∀ x,d.amin≤a' (t,x) ∧ a' (t,x)≤d.amax) :
    OriginalLSVCoefficientValues :=
  { d with a := a',a_measurable := ham,a_bounds := hab }

/-- The completed integral uses only the horizon and its grids. Replacing
the variance leaves this integral interface unchanged. -/
theorem withScalarVariance_itoIntegral_iff (d : OriginalLSVCoefficientValues)
    (a' : ℝ × ℝ → ℝ) (ham : Measurable a')
    (hab : ∀ t∈Icc 0 d.T,∀ x,d.amin≤a' (t,x) ∧ a' (t,x)≤d.amax)
    (hT : 0≤d.T) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (F : ℝ → Ω → ℝ)
    (J : Icc (0:ℝ) d.T → Ω → ℝ) :
    (d.withScalarVariance a' ham hab).IsUniformGridItoIntegral hT μ ℱ W F J ↔
      d.IsUniformGridItoIntegral hT μ ℱ W F J := by
  constructor <;> intro h
  · exact ⟨h.integrand_measurable,h.integrand_bounded,h.integral_memLp,h.approximation⟩
  · exact ⟨h.integrand_measurable,h.integrand_bounded,h.integral_memLp,h.approximation⟩

theorem scalarApproximation_smooth (d : OriginalLSVCoefficientValues) (n : ℕ) :
    ContDiff ℝ ∞ (originalLocalVarianceApproximation d.T d.amin n d.a) := by
  let f := extendedFactorDiffusion d.T d.amin d.a
  have hb := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds
  have hm := extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable
  have hi : LocallyIntegrable f volume := factorGrowth_locallyIntegrable f hm
    (bounded_factor_growth f d.amax (d.amin_pos.le.trans d.amin_le_amax) (fun z => by
      rw [abs_of_pos (d.amin_pos.trans_le (hb z).1)]
      exact (hb z).2))
  exact joinedCoefficientApproximation_smooth n f d.amin hi

theorem scalarApproximation_bounds (d : OriginalLSVCoefficientValues) (n : ℕ) (z : ℝ × ℝ) :
    d.amin≤originalLocalVarianceApproximation d.T d.amin n d.a z ∧
      originalLocalVarianceApproximation d.T d.amin n d.a z≤d.amax :=
  joinedCoefficientApproximation_bounds n (extendedFactorDiffusion d.T d.amin d.a)
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable)
    d.amin d.amax d.amin ⟨le_rfl,d.amin_le_amax⟩
    (local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds) z.1 z.2

/-- Concrete mollified, joined and periodised local variance, lifted to
the real line inside the same scalar data structure. This defines processes
on the line, distinct from recentered circle laws. All grids have
definitionally the original horizon. -/
def scalarApproximationData (d : OriginalLSVCoefficientValues) (n : ℕ) :
    OriginalLSVCoefficientValues :=
  d.withScalarVariance (originalLocalVarianceApproximation d.T d.amin n d.a)
    (d.scalarApproximation_smooth n).continuous.measurable
    (fun t _ x => d.scalarApproximation_bounds n (t,x))

theorem scalarApproximationData_identification (d : OriginalLSVCoefficientValues) (n : ℕ) :
    (d.scalarApproximationData n).T=d.T ∧
    (d.scalarApproximationData n).amin=d.amin ∧
    (d.scalarApproximationData n).amax=d.amax ∧
    (d.scalarApproximationData n).a=originalLocalVarianceApproximation d.T d.amin n d.a ∧
    (d.scalarApproximationData n).b=d.b ∧
    (d.scalarApproximationData n).eta=d.eta ∧
    (d.scalarApproximationData n).ell=d.ell ∧
    (d.scalarApproximationData n).rho=d.rho :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The same approximation family satisfies H1 with one common derivative
budget. Classical derivatives are explicitly identified as weak derivatives;
no derivative hypothesis on an approximating solution is postulated. -/
theorem scalarApproximationData_H1
    (d : OriginalLSVCoefficientValues) (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K)
    (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x))) :
    ∃ C : ℝ,0≤C ∧ ∀ n,
      let a := (d.scalarApproximationData n).a
      let Dn := scalarSpatialDerivative a
      let DDn := scalarSpatialDerivative Dn
      Measurable Dn ∧ Measurable DDn ∧
      (∀ z,|Dn z|+|DDn z|≤C) ∧
      (∀ t,HasWeakScalarDerivative (fun x => a (t,x)) (fun x => Dn (t,x)) ∧
        HasWeakScalarDerivative (fun x => Dn (t,x)) (fun x => DDn (t,x))) ∧
      (∀ t,Continuous (fun x => a (t,x))) := by
  obtain ⟨hs,-,-,⟨C,hC,hd⟩,-⟩ := originalLocalVarianceApproximation_properties
    d.T d.amin d.amax K d.amin_pos d.amin_le_amax hK d.a D DD d.a_measurable hD hDD
    d.a_bounds hb hsec
  refine ⟨C,hC,?_⟩
  intro n
  let a := (d.scalarApproximationData n).a
  have has : ContDiff ℝ ∞ a := hs n
  have hDs := scalarSpatialDerivative_smooth a has
  have hDDs := scalarSpatialDerivative_smooth _ hDs
  have he (t) : (fun x => scalarSpatialDerivative a (t,x))=deriv (fun x => a (t,x)) :=
    funext (fun x => scalarSpatialDerivative_eq_deriv a has t x)
  refine ⟨hDs.continuous.measurable,hDDs.continuous.measurable,?_,?_,?_⟩
  · intro z
    rw [scalarSpatialDerivative_eq_deriv _ hDs,scalarSpatialDerivative_eq_deriv a has,he]
    exact hd n z.1 z.2
  · intro t
    constructor
    · rw [he]
      exact smooth_hasWeakScalarDerivative _ (has.comp (contDiff_const.prodMk contDiff_id))
    · have he2 := funext (fun x => scalarSpatialDerivative_eq_deriv _ hDs t x)
      rw [he2]
      exact smooth_hasWeakScalarDerivative _ (hDs.comp (contDiff_const.prodMk contDiff_id))
  · intro t
    exact (has.comp (contDiff_const.prodMk contDiff_id)).continuous

/-- One spatial Lipschitz constant for the entire approximating family,
including the constant time extension. The constant is extracted before
the approximation index, and is thus independent of n. -/
theorem scalarApproximation_common_extended_lipschitz
    (d : OriginalLSVCoefficientValues) (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K)
    (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x))) :
    ∃ L : ℝ≥0,∀ n,∀ᵐ s ∂volume,LipschitzWith L
      (fun x => extendedFactorDiffusion d.T d.amin (d.scalarApproximationData n).a (s,x)) := by
  obtain ⟨hs,-,-,⟨C,hC,hd⟩,-⟩ := originalLocalVarianceApproximation_properties
    d.T d.amin d.amax K d.amin_pos d.amin_le_amax hK d.a D DD d.a_measurable hD hDD
    d.a_bounds hb hsec
  let L : ℝ≥0 := ⟨C,hC⟩
  have hLip (n : ℕ) (s : ℝ) : LipschitzWith L (fun x => (d.scalarApproximationData n).a (s,x)) := by
    apply lipschitzWith_of_nnnorm_deriv_le
      (((hs n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖deriv (fun y => originalLocalVarianceApproximation d.T d.amin n d.a (s,y)) x‖≤C
    rw [Real.norm_eq_abs]
    have hh := hd n s x
    linarith [abs_nonneg (deriv (deriv (fun y => originalLocalVarianceApproximation d.T d.amin n d.a (s,y))) x)]
  refine ⟨L,fun n => ae_of_all _ (fun s => ?_)⟩
  by_cases ht : s∈Icc 0 d.T
  · simpa only [extendedFactorDiffusion,ite_eq_left ht] using hLip n s
  · simpa only [extendedFactorDiffusion,ite_eq_right ht] using
      (LipschitzWith.const d.amin).weaken (show 0≤L from bot_le)

/-- Actual strong solutions for every member of the concrete scalar
coefficient approximation, on the prescribed Brownian input space. H1 for
these coefficients is supplied by the preceding theorem, not assumed.
The initial law is arbitrary, with no added moment requirement. -/
theorem scalarApproximation_exists_strong_solution
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (n : ℕ) (μ₀ : ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (ξ : Ω → ℝ) (hξ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] ξ)
    (hξlaw : HasLaw ξ (μ₀:Measure ℝ) ν)
    (V : Icc (0:ℝ) d.T → Ω → ℝ) (hV : FiniteHorizonBrownian d.T hT.le ν 𝒢 V) :
    ∃ F : ℝ × C(Icc (0:ℝ) d.T,ℝ) → C(Icc (0:ℝ) d.T,ℝ),Measurable F ∧
      ∃ C : Ω → C(Icc (0:ℝ) d.T,ℝ),Measurable C ∧
        (∀ᵐ ζ ∂ν,∀ t,C ζ t=V t ζ) ∧
        FiniteHorizonBrownian d.T hT.le ν (relativeCompletedFiltration ν 𝒢) V ∧
        (d.scalarApproximationData n).IsScalarItoSolution hT.le ν
          (relativeCompletedFiltration ν 𝒢) V (fun ζ => F (ξ ζ,C ζ)) ∧
        (∀ᵐ ζ ∂ν,F (ξ ζ,C ζ) ⟨0,le_rfl,hT.le⟩=ξ ζ) := by
  obtain ⟨B,hB,hH⟩ := d.scalarApproximationData_H1 D DD K hK hD hDD hb hsec
  obtain ⟨hDn,hDDn,hbound,hweak,hcont⟩ := hH n
  exact (d.scalarApproximationData n).scalarSDE_exists_strong_solution hT
    (scalarSpatialDerivative (d.scalarApproximationData n).a)
    (scalarSpatialDerivative (scalarSpatialDerivative (d.scalarApproximationData n).a))
    B hB hDn hDDn (ae_of_all _ hbound) (ae_of_all _ hweak) (ae_of_all _ hcont)
    μ₀ ν 𝒢 ξ hξ hξlaw V hV

end OriginalLSVCoefficientValues
end
end LSV
