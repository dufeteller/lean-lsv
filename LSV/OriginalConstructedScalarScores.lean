import LSV.ClassicalScalarScoreBudgets
import LSV.OriginalScalarClassicalFamily
import LSV.OriginalLocalVarianceApproximation
import Mathlib.Analysis.Calculus.Deriv.Shift

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Uniform score estimates for the ACTUALLY CONSTRUCTED scalar densities.
Only the original coefficient values and the weak first/second spatial
derivative hypotheses enter. The constant is chosen before n and before
the initial law; no scalar curve, initial score, or positive density bound
is passed as an assumption. -/
theorem scalarClassicalDensity_uniform_scores (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (K p : ℝ) (hK : 0≤K) (hp : 0<p)
    (D DD : ℝ × ℝ → ℝ) (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x))) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, ∀ lam : ℝ, ∀ hlam : 0≤lam,
      ∀ μ₀ : ProbabilityMeasure (ℝ × ℝ), ∀ t∈Ioc 0 d.T,
      let g := d.scalarClassicalDensity hT n lam hlam μ₀
      (∫ x in Icc 0 (2*driftTorusRadius n), g.jet 0 (t,x)*|g.score (t,x)|^p)≤
        C*(1+(1/t)^(p/2)) := by
  obtain ⟨-,-,hval,⟨Kd,hKd,hder⟩,-⟩ := originalLocalVarianceApproximation_properties
    d.T d.amin d.amax K d.amin_pos d.amin_le_amax hK d.a D DD
    d.a_measurable hDm hDDm d.a_bounds hb hsec
  obtain ⟨C,hC,hscore⟩ := ClassicalPeriodicScalarDensity.scalar_score_uniform_constant
    d.amin Kd p d.amin_pos hKd hp
  refine ⟨C,hC,?_⟩
  intro n lam hlam μ₀ t ht
  let I := d.scalarWeakInput hT n lam hlam μ₀
  let g := d.scalarClassicalDensity hT n lam hlam μ₀
  have hc := (d.scalarWeakInput_identification hT n lam hlam μ₀).1
  apply hscore I g _ _ t ht
  · intro s _ x
    change d.amin≤I.a (s,x)
    rw [hc]
    exact (hval n (s,x-driftTorusRadius n)).1
  · intro s _ x
    change |deriv (fun y => I.a (s,y)) x|+|deriv (deriv (fun y => I.a (s,y))) x|≤Kd
    rw [hc]
    have hd : deriv (fun y => originalLocalVarianceApproximation d.T d.amin n d.a (s,y-driftTorusRadius n))=
        (fun y => deriv (fun z => originalLocalVarianceApproximation d.T d.amin n d.a (s,z)) (y-driftTorusRadius n)) :=
      funext (fun y => deriv_comp_sub_const
        (fun z => originalLocalVarianceApproximation d.T d.amin n d.a (s,z)) (driftTorusRadius n) y)
    rw [hd,deriv_comp_sub_const]
    exact hder n s (x-driftTorusRadius n)

end OriginalLSVCoefficientValues
end
end LSV
