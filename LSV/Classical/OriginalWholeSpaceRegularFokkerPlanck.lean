import LSV.Classical.OriginalWholeSpaceRootRegularity
import LSV.Classical.OriginalWholeSpaceFokkerPlanck

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- One original-data construction supplies the nonlinear Fokker--Planck
solution, all its identified fluxes, its continuous law curve and initial
trace, and both actual weak spatial root derivatives for every 1<r<2.
The same density and subsequence underlie all conclusions. This is the
real-factor G0 analytic theorem, not a stochastic superposition theorem
and not the extension to finite-moment/Heston classes. -/
theorem original_whole_space_regular_fokker_planck
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      WholeSpaceFokkerPlanck C ∧ WholeSpaceRootRegularity d.T C.density := by
  obtain ⟨C,H⟩:=d.original_whole_space_fokker_planck hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec hc
  exact ⟨C,H,WholeSpaceDensityCurve.root_regular
    d hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec C H.fluxes.core⟩

end OriginalLSVCoefficientValues
end
end LSV
