import LSV.Classical.WholeSpaceGaussianKilledDynkin

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Retain all stopped test identities, not just the cutoff indexed by
the localization. This permits later fixed-radius exit estimates for the
same path laws and the same Euler subsequences. It does not itself prove
their tightness as the localization tends to infinity. -/
theorem localizedGaussianEuler_exists_all_killed_dynkin_subsequence
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),∃σ : ℕ→ℕ,
      StrictMono σ ∧
      Tendsto (fun j=>C.localizedGaussianEulerContinuousLaw H ε m (σ j)) atTop (𝓝 P) ∧
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
      d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε m) P ∧
      ∀R : ℝ,∀φ : ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        (∀z,R≤‖z‖→φ z=0)→tsupport φ⊆Metric.closedBall 0 ((m:ℝ)+1)→
        ∀t : Icc (0:ℝ) d.T,
          (∫z,φ z ∂planarKilledLaw d.T P R t)=
            (∫z,φ z ∂(spatialGaussianSmoothedLaw μ₀ ε:Measure (ℝ×ℝ)))+
              ∫w,C.timeGaussianGenerator ε φ w ∂planarKilledOccupation d.T hT.le P R t := by
  obtain ⟨P,σ,hσ,hlim,hinit,hmart,hsde⟩:=
    C.localizedGaussianEuler_exists_path_sde H hlampos hi₀ ε hε m
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε m
  have hbd:=hb.mono (fun t ht i=>(ht.1 i).1)
  have hLd:=hb.mono (fun t ht i=>(ht.1 i).2)
  have hbc:=hb.mono (fun t ht i=>(ht.2 i).1)
  have hLc:=hb.mono (fun t ht i=>(ht.2 i).2)
  refine ⟨P,σ,hσ,hlim,hinit,hsde,?_⟩
  intro R φ hφ hcφ hzero hsupp t
  have hM:=(C.localizedGaussianField H ε m).euler_limit_generator_martingales
    ε K d.T hε hK hT L hbd hLd hbc hLc
    (C.localizedGaussianCovariance_elliptic H ε hε m)
    (C.timeGaussianLaw ε 0) σ hσ P hlim φ hφ hcφ
  obtain ⟨A,hA⟩:=hφ.continuous.bounded_above_of_compact_support hcφ
  obtain ⟨B,hB,L',hg⟩:=(C.localizedGaussianField H ε m).generator_compact_test_bounds_lipschitz
    K hK L hbd hLd hbc hLc φ hφ hcφ
  have he:=d.planar_killed_dynkin hT (C.localizedGaussianField H ε m) φ hφ A B hB hA
    (hg.mono (fun t ht=>ht.1)) P hM R hzero t
  have hstart : planarPathMarginal d.T hT.le P 0=spatialGaussianSmoothedLaw μ₀ ε :=
    (planarPathMarginal_of_mem d.T hT.le P ⟨0,le_rfl,hT.le⟩).trans hinit
  rw [hstart] at he
  refine he.trans (congrArg (fun z:ℝ=>(∫z,φ z
    ∂(spatialGaussianSmoothedLaw μ₀ ε:Measure (ℝ×ℝ)))+z) ?_)
  apply integral_congr_ae
  filter_upwards [planarKilledOccupation_time_mem d.T hT.le P R t] with w hw
  exact C.localizedGaussianGenerator_eq_on_test H ε m φ hsupp w.1
    ⟨hw.1.le,hw.2.trans t.2.2⟩ w.2

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
