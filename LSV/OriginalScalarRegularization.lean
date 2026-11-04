import LSV.OriginalScalarWeakFamily
import LSV.ScalarSmoothedEquation
import LSV.ScalarGaussianCommutator
import LSV.ScalarGaussianRecovery
import LSV.OriginalLocalVarianceApproximation
import Mathlib.Analysis.Calculus.Deriv.Shift

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Explicit regularization of the actual scalar family, not a newly
postulated scalar solution. ε is a spatial Gaussian variance. -/
def scalarGaussianDensity (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (ε : ℝ) (he : 0<ε) : ℝ → ℝ → ℝ :=
  let I := d.scalarWeakInput hT n lam hlam μ₀
  I.smoothedDensity (ScalarPeriodicKernel.gaussian I.L ε I.hL he)

def scalarGaussianFlux (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (ε : ℝ) (he : 0<ε) : ℝ → ℝ → ℝ :=
  let I := d.scalarWeakInput hT n lam hlam μ₀
  I.smoothedFlux (ScalarPeriodicKernel.gaussian I.L ε I.hL he)

theorem scalarGaussianDensity_properties (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (ε : ℝ) (he : 0<ε) (t : ℝ) :
    let q := d.scalarGaussianDensity hT n lam hlam μ₀ ε he
    ContDiff ℝ ∞ (q t) ∧ Function.Periodic (q t) (2*driftTorusRadius n) ∧
      (∀ x, 0<q t x) ∧ (∫ x in Icc 0 (2*driftTorusRadius n), q t x)=1 :=
  (d.scalarWeakInput hT n lam hlam μ₀).gaussian_smoothedDensity_properties ε he t

/-- The coefficient is inside the convolution in the exact PDE. Replacing
this flux by a_n q_{n,ε} would discard the commutator estimated below. -/
theorem scalarGaussianDensity_equation (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (ε : ℝ) (he : 0<ε) (t : ℝ) (ht : t∈Ioo 0 d.T) (x : ℝ) :
    let q := d.scalarGaussianDensity hT n lam hlam μ₀ ε he
    let A := d.scalarGaussianFlux hT n lam hlam μ₀ ε he
    HasDerivAt (fun s => q s x) ((deriv (deriv (A t)) x+deriv (A t) x)/2) t :=
  (d.scalarWeakInput hT n lam hlam μ₀).smoothedDensity_hasDerivAt_time _ t ht x

/-- Recovery concerns the original selected law at every fixed time,
including t=0; no unrelated subsequence or scalar limit is substituted. -/
theorem scalarGaussianDensity_recovers_law (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (ε : ℕ → ℝ) (he : ∀ j, 0<ε j) (hε : Tendsto ε atTop (𝓝 0))
    (t : ℝ) (h : C(UnitAddCircle,ℝ)) :
    Tendsto (fun j => ∫ x in Icc 0 (2*driftTorusRadius n),
      h ((x/(2*driftTorusRadius n) : ℝ) : UnitAddCircle)*
        d.scalarGaussianDensity hT n lam hlam μ₀ (ε j) (he j) t x)
      atTop (𝓝 (∫ z, h z ∂(d.scalarLaw hT n lam hlam μ₀ t : Measure UnitAddCircle))) :=
  ScalarPeriodicKernel.gaussian_average_test_tendsto _
    (d.scalarWeakInput hT n lam hlam μ₀).hL ε he hε _ h

/-- The ORIGINAL weak derivative assumptions give a common commutator
constant. It precedes n, time, the initial law and the smoothing variance.
No third derivative, score, positivity of q_n or density lower bound occurs. -/
theorem scalarGaussian_commutator_uniform (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (Ka : ℝ) (hKa : 0≤Ka) (D DD : ℝ × ℝ → ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T}, |D z|+|DD z|≤Ka)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x))) :
    ∃ C : ℝ, 0≤C ∧ ∀ n lam (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
      ε (he : 0<ε) t,
      (∫ x in Icc 0 (2*driftTorusRadius n),
        |d.scalarGaussianFlux hT n lam hlam μ₀ ε he t x-
          originalLocalVarianceApproximation d.T d.amin n d.a (t,x-driftTorusRadius n)*
            d.scalarGaussianDensity hT n lam hlam μ₀ ε he t x|)≤C*Real.sqrt ε := by
  obtain ⟨-,-,-,⟨B,hB,hder⟩,-⟩ := originalLocalVarianceApproximation_properties
    d.T d.amin d.amax Ka d.amin_pos d.amin_le_amax hKa d.a D DD
    d.a_measurable hDm hDDm d.a_bounds hb hsec
  refine ⟨B*standardGaussianAbsMoment,mul_nonneg hB standardGaussianAbsMoment_nonnegative,?_⟩
  intro n lam hlam μ₀ ε he t
  let I := d.scalarWeakInput hT n lam hlam μ₀
  let P : ScalarPeriodicKernel I.L := {
    value := fun x => I.a (t,x)
    smooth := I.smooth_a.comp (contDiff_const.prodMk contDiff_id)
    periodic := I.periodic_a t }
  have hLip : LipschitzWith (⟨B,hB⟩ : NNReal) P.value := by
    apply lipschitzWith_of_nnnorm_deriv_le (P.smooth.differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖deriv (fun y => originalLocalVarianceApproximation d.T d.amin n d.a
      (t,y-driftTorusRadius n)) x‖≤B
    rw [deriv_comp_sub_const (fun y => originalLocalVarianceApproximation d.T d.amin n d.a (t,y))
      (driftTorusRadius n) x,Real.norm_eq_abs]
    have hd := hder n t (x-driftTorusRadius n)
    linarith [abs_nonneg (deriv (deriv
      (fun y => originalLocalVarianceApproximation d.T d.amin n d.a (t,y))) (x-driftTorusRadius n))]
  have hbound := P.gaussian_commutator_L1_bound I.hL ⟨B,hB⟩ hLip ε he
    (I.weakLaw t) (I.circleCoefficient t) (I.circleCoefficient_rep t)
  change (∫ x in Icc 0 I.L, |I.smoothedFlux (ScalarPeriodicKernel.gaussian I.L ε I.hL he) t x-
    P.value x*I.smoothedDensity (ScalarPeriodicKernel.gaussian I.L ε I.hL he) t x|)≤_
  calc
    _ ≤ B*Real.sqrt ε*standardGaussianAbsMoment := hbound
    _ = _ := by ring

end OriginalLSVCoefficientValues
end
end LSV
