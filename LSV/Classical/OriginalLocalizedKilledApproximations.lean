import LSV.Classical.OriginalWholeSpaceRegularFokkerPlanck
import LSV.Classical.WholeSpaceGaussianKilledDynkin

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Original G0 data supply actual localized diffusions and the exact
exit-cutoff Dynkin identities of their killed laws. The same analytic C
and its unlocalized Gaussian generator occur throughout. Comparison of
the killed laws with C's Gaussian marginals remains a separate obligation. -/
theorem original_localized_killed_approximations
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
    ∃C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      ∃H : WholeSpaceFokkerPlanck C,
      WholeSpaceRootRegularity d.T C.density ∧
      ∀ε : ℝ,0<ε→∀n : ℕ,∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
        P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
        d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H.fluxes ε (4*n+3)) P ∧
        ∀t : Icc (0:ℝ) d.T,
          (∫z,spatialSmoothCutoff n z ∂planarKilledLaw d.T P (2*((n:ℝ)+1)) t)=
            (∫z,spatialSmoothCutoff n z ∂(spatialGaussianSmoothedLaw μ₀ ε:Measure (ℝ×ℝ)))+
              ∫w,C.timeGaussianGenerator ε (spatialSmoothCutoff n) w
                ∂planarKilledOccupation d.T hT.le P (2*((n:ℝ)+1)) t := by
  obtain ⟨C,H,hreg⟩:=d.original_whole_space_regular_fokker_planck
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec hc
  exact ⟨C,H,hreg,fun ε hε n=>C.localizedGaussianEuler_exists_exit_dynkin H.fluxes hlam hi₀ ε hε n⟩

end OriginalLSVCoefficientValues
end
end LSV
