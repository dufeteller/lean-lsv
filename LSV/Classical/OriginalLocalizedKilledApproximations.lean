import LSV.Classical.OriginalWholeSpaceRegularFokkerPlanck
import LSV.Classical.WholeSpaceGaussianKilledDynkin
import LSV.Classical.WholeSpaceGaussianDiagonalMarginals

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

/-- Original data yield the same analytic curve and actual diagonal
diffusions whose one-time marginals converge to that curve. -/
theorem original_localized_diagonal_approximations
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
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
    (ε : ℕ→ℝ) (hε : ∀m,0<ε m) (he : Tendsto ε atTop (𝓝 0)) :
    ∃C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
      ∃H : WholeSpaceFokkerPlanck C,
      WholeSpaceRootRegularity d.T C.density ∧
        ∃n : ℕ→ℕ, ∃P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
          (∀m,m≤n m) ∧
          (∀m,(P m).map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ (ε m)) ∧
          (∀m,d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H.fluxes (ε m) (4*n m+3)) (P m)) ∧
          (∀m,∀t : Icc (0:ℝ) d.T,planarKilledLaw d.T (P m) (2*((n m:ℝ)+1)) t≤
            (C.timeGaussianLaw (ε m) t.1:Measure (ℝ×ℝ))) ∧
          (∀m,(P m:Measure _).real
            {f | ¬PlanarPathAlive (2*((n m:ℝ)+1)) ⟨d.T,hT.le,le_rfl⟩ f}≤ε m) ∧
          ∀t : Icc (0:ℝ) d.T,Tendsto (fun m=>planarPathMarginal d.T hT.le (P m) t.1)
            atTop (𝓝 (C.law t.1)) := by
  obtain ⟨C,H,hreg⟩ := d.original_whole_space_regular_fokker_planck
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec hc
  exact ⟨C,H,hreg,C.localizedGaussianEuler_diagonal_marginals H.fluxes hlam hi₀ ε hε he⟩

end OriginalLSVCoefficientValues
end
end LSV
