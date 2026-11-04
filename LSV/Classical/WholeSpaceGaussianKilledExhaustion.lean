import LSV.Classical.WholeSpaceGaussianKilledDynkin
import LSV.Classical.WholeSpaceGaussianOccupation
import LSV.PlanarKilledOccupationDomination
import LSV.PlanarKilledMarginalExhaustion

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Comparison of the actual surviving marginals implies domination by
the full reference occupation. No separate occupation hypothesis is used. -/
theorem timeGaussianKilledOccupation_le
    (ε : ℝ) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R : ℝ)
    (hd : ∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T P R s≤
      (C.timeGaussianLaw ε s.1:Measure (ℝ×ℝ))) (t : Icc (0:ℝ) d.T) :
    planarKilledOccupation d.T hT.le P R t≤
      (compactTimeMeasure d.T)⊗ₘnarrowContinuousKernel (C.timeGaussianLaw ε)
        (C.timeGaussianLaw_continuous ε) := by
  apply (planarKilledOccupation_le_curve d.T hT.le P R t
    (C.timeGaussianLaw ε) (C.timeGaussianLaw_continuous ε) hd).trans
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.compProd_apply hA,Measure.compProd_apply hA]
  apply lintegral_mono' _ le_rfl
  apply Measure.restrict_mono _ le_rfl
  intro s hs
  exact ⟨hs.1.le,hs.2.trans t.2.2⟩

/-- Once the actual bounded-domain comparison is established, the proved
Dynkin identities and the original flux budgets force mass exhaustion.
The path laws may vary with n; no common probability space or consistency
of stopped paths is required. The remaining comparison is explicit. -/
theorem timeGaussianKilled_exhaustion
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (hε : 0<ε)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hd : ∀n,∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) s≤
      (C.timeGaussianLaw ε s.1:Measure (ℝ×ℝ)))
    (hdy : ∀n,∀t:Icc (0:ℝ) d.T,
      (∫z,spatialSmoothCutoff n z ∂planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) t)=
        (∫z,spatialSmoothCutoff n z ∂(spatialGaussianSmoothedLaw μ₀ ε:Measure (ℝ×ℝ)))+
          ∫w,C.timeGaussianGenerator ε (spatialSmoothCutoff n) w
            ∂planarKilledOccupation d.T hT.le (P n) (2*((n:ℝ)+1)) t)
    (t : Icc (0:ℝ) d.T) :
    Tendsto (fun n=>1-(planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) t).real univ)
      atTop (𝓝 0) ∧
    ∀f:ℝ×ℝ→ℝ,Measurable f→(∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
      Tendsto (fun n=>∫z,f z ∂planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) t)
        atTop (𝓝 (∫z,f z ∂(C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ)))) := by
  apply killed_laws_exhaust_dominated_probability (spatialGaussianSmoothedLaw μ₀ ε)
    (C.timeGaussianLaw ε t.1)
    (fun n=>planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) t) (fun n=>hd n t)
    ((compactTimeMeasure d.T)⊗ₘnarrowContinuousKernel (C.timeGaussianLaw ε)
      (C.timeGaussianLaw_continuous ε))
    (fun n=>planarKilledOccupation d.T hT.le (P n) (2*((n:ℝ)+1)) t)
    (fun n=>C.timeGaussianKilledOccupation_le ε (P n) _ (hd n) t)
    (C.timeGaussianGeneratorVector ε) (C.timeGaussianGeneratorVector_integrable H ε hε)
  intro n
  simpa only [C.timeGaussianGeneratorVector_generator] using hdy n t

/-- With the bounded-domain comparison in hand, actual marginal laws of
the varying localized diffusions converge to the prescribed Gaussian law.
This uses exhaustion of surviving masses, not an unjustified identification
of a finite-cutoff marginal with the uncut reference. -/
theorem timeGaussianLocalizedMarginals_converge_of_comparison
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (hε : 0<ε)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hd : ∀n,∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) s≤
      (C.timeGaussianLaw ε s.1:Measure (ℝ×ℝ)))
    (hdy : ∀n,∀t:Icc (0:ℝ) d.T,
      (∫z,spatialSmoothCutoff n z ∂planarKilledLaw d.T (P n) (2*((n:ℝ)+1)) t)=
        (∫z,spatialSmoothCutoff n z ∂(spatialGaussianSmoothedLaw μ₀ ε:Measure (ℝ×ℝ)))+
          ∫w,C.timeGaussianGenerator ε (spatialSmoothCutoff n) w
            ∂planarKilledOccupation d.T hT.le (P n) (2*((n:ℝ)+1)) t)
    (t : Icc (0:ℝ) d.T) :
    ∀f:ℝ×ℝ→ℝ,Measurable f→(∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
      Tendsto (fun n=>∫z,f z ∂(planarPathMarginal d.T hT.le (P n) t.1:Measure (ℝ×ℝ)))
        atTop (𝓝 (∫z,f z ∂(C.timeGaussianLaw ε t.1:Measure (ℝ×ℝ)))) := by
  have he:=C.timeGaussianKilled_exhaustion H ε hε P hd hdy t
  exact planarPathMarginal_all_tests_tendsto_of_killed d.T hT.le P
    (fun n=>2*((n:ℝ)+1)) t (C.timeGaussianLaw ε t.1) he.1 he.2

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
