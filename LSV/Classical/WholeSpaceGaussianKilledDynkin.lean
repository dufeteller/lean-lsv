import LSV.Classical.WholeSpaceGaussianLocalizedWeakSolution
import LSV.Classical.WholeSpaceGaussianLocalizedGenerator
import LSV.PlanarKilledDynkin

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- For the genuine localized diffusion, all killed-domain Dynkin
identities hold with its own surviving occupation. On tests supported
inside the coefficient equality region the generator is the uncut one.
No domination by the reference Gaussian curve is claimed here. -/
theorem localizedGaussianEuler_exists_killed_dynkin
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
      d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε m) P ∧
      ∀R : ℝ,∀φ : ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        (∀z,R≤‖z‖→φ z=0)→
        tsupport φ⊆Metric.closedBall 0 ((m:ℝ)+1)→
        ∀t : Icc (0:ℝ) d.T,
          (∫z,φ z ∂planarKilledLaw d.T P R t)=
            (∫z,φ z ∂(spatialGaussianSmoothedLaw μ₀ ε:Measure (ℝ×ℝ)))+
              ∫w,C.timeGaussianGenerator ε φ w ∂planarKilledOccupation d.T hT.le P R t := by
  obtain ⟨P,hinit,hsde,hweak⟩:=C.localizedGaussianEuler_exists_weak_solution H hlampos hi₀ ε hε m
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε m
  have hbd:=hb.mono (fun t ht i=>(ht.1 i).1)
  have hLd:=hb.mono (fun t ht i=>(ht.1 i).2)
  have hbc:=hb.mono (fun t ht i=>(ht.2 i).1)
  have hLc:=hb.mono (fun t ht i=>(ht.2 i).2)
  refine ⟨P,hinit,hsde,?_⟩
  intro R φ hφ hcφ hzero hsupp t
  obtain ⟨A,hA⟩:=hφ.continuous.bounded_above_of_compact_support hcφ
  obtain ⟨B,hB,L',hg⟩:=(C.localizedGaussianField H ε m).generator_compact_test_bounds_lipschitz
    K hK L hbd hLd hbc hLc φ hφ hcφ
  have he:=d.planar_killed_dynkin hT (C.localizedGaussianField H ε m) φ hφ A B hB hA
    (hg.mono (fun t ht=>ht.1)) P (hweak φ hφ hcφ).1 R hzero t
  have hstart : planarPathMarginal d.T hT.le P 0=spatialGaussianSmoothedLaw μ₀ ε := by
    have hz:=planarPathMarginal_of_mem d.T hT.le P ⟨0,le_rfl,hT.le⟩
    exact hz.trans hinit
  rw [hstart] at he
  refine he.trans (congrArg (fun z:ℝ=>(∫z,φ z ∂(spatialGaussianSmoothedLaw μ₀ ε:Measure (ℝ×ℝ)))+z) ?_)
  apply integral_congr_ae
  filter_upwards [planarKilledOccupation_time_mem d.T hT.le P R t] with w hw
  exact C.localizedGaussianGenerator_eq_on_test H ε m φ hsupp w.1
    ⟨hw.1.le,hw.2.trans t.2.2⟩ w.2

/-- The concrete exit tests required for the non-explosion estimate now
have a proved Dynkin identity for actual paths and their occupation.
Index 4n+3 leaves a spatial buffer: the coefficients agree with the uncut
field up to radius 4(n+1), while paths are killed at radius 2(n+1). -/
theorem localizedGaussianEuler_exists_exit_dynkin
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
      d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) P ∧
      ∀t : Icc (0:ℝ) d.T,
        (∫z,spatialSmoothCutoff n z ∂planarKilledLaw d.T P (2*((n:ℝ)+1)) t)=
          (∫z,spatialSmoothCutoff n z ∂(spatialGaussianSmoothedLaw μ₀ ε:Measure (ℝ×ℝ)))+
            ∫w,C.timeGaussianGenerator ε (spatialSmoothCutoff n) w
              ∂planarKilledOccupation d.T hT.le P (2*((n:ℝ)+1)) t := by
  obtain ⟨P,hinit,hsde,hdy⟩:=C.localizedGaussianEuler_exists_killed_dynkin H hlampos hi₀ ε hε (4*n+3)
  refine ⟨P,hinit,hsde,?_⟩
  apply hdy (2*((n:ℝ)+1)) (spatialSmoothCutoff n)
    (spatialSmoothCutoff_smooth n) (spatialSmoothCutoff_compact n)
  · intro z hz
    apply spatialSmoothCutoff_zero_of_outer n z
    simpa only [Prod.norm_def,Real.norm_eq_abs,le_max_iff] using hz
  · have hr : 2*((n:ℝ)+1)≤((4*n+3:ℕ):ℝ)+1 := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact (spatialSmoothCutoff_tsupport_closedBall n).trans
      (Metric.closedBall_subset_closedBall hr)

/-- The exit identity can be retained together with the actual Euler
subsequence. This prevents choosing an unrelated path law when the
discrete comparison is subsequently passed to the continuous limit. -/
theorem localizedGaussianEuler_exists_exit_dynkin_subsequence
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ),∃σ : ℕ→ℕ,
      StrictMono σ ∧
      Tendsto (fun j=>C.localizedGaussianEulerContinuousLaw H ε (4*n+3) (σ j)) atTop (𝓝 P) ∧
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ ε ∧
      d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H ε (4*n+3)) P ∧
      ∀t : Icc (0:ℝ) d.T,
        (∫z,spatialSmoothCutoff n z ∂planarKilledLaw d.T P (2*((n:ℝ)+1)) t)=
          (∫z,spatialSmoothCutoff n z ∂(spatialGaussianSmoothedLaw μ₀ ε:Measure (ℝ×ℝ)))+
            ∫w,C.timeGaussianGenerator ε (spatialSmoothCutoff n) w
              ∂planarKilledOccupation d.T hT.le P (2*((n:ℝ)+1)) t := by
  obtain ⟨P,σ,hσ,hlim,hinit,hmart,hsde⟩:=C.localizedGaussianEuler_exists_path_sde H hlampos hi₀ ε hε (4*n+3)
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε (4*n+3)
  have hbd:=hb.mono (fun t ht i=>(ht.1 i).1)
  have hLd:=hb.mono (fun t ht i=>(ht.1 i).2)
  have hbc:=hb.mono (fun t ht i=>(ht.2 i).1)
  have hLc:=hb.mono (fun t ht i=>(ht.2 i).2)
  have hM:=(C.localizedGaussianField H ε (4*n+3)).euler_limit_generator_martingales
    ε K d.T hε hK hT L hbd hLd hbc hLc
    (C.localizedGaussianCovariance_elliptic H ε hε (4*n+3))
    (C.timeGaussianLaw ε 0) σ hσ P hlim (spatialSmoothCutoff n)
    (spatialSmoothCutoff_smooth n) (spatialSmoothCutoff_compact n)
  obtain ⟨B,hB,L',hg⟩:=(C.localizedGaussianField H ε (4*n+3)).generator_compact_test_bounds_lipschitz
    K hK L hbd hLd hbc hLc (spatialSmoothCutoff n)
    (spatialSmoothCutoff_smooth n) (spatialSmoothCutoff_compact n)
  have hA (z) : |spatialSmoothCutoff n z|≤1 := by
    rw [abs_of_nonneg (spatialSmoothCutoff_bounds n z).1]
    exact (spatialSmoothCutoff_bounds n z).2
  have hzero (z) (hz : 2*((n:ℝ)+1)≤‖z‖) : spatialSmoothCutoff n z=0 := by
    apply spatialSmoothCutoff_zero_of_outer n z
    simpa only [Prod.norm_def,Real.norm_eq_abs,le_max_iff] using hz
  have hsupp : tsupport (spatialSmoothCutoff n)⊆Metric.closedBall 0 (((4*n+3:ℕ):ℝ)+1) := by
    apply (spatialSmoothCutoff_tsupport_closedBall n).trans
    apply Metric.closedBall_subset_closedBall
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨P,σ,hσ,hlim,hinit,hsde,?_⟩
  intro t
  have he:=d.planar_killed_dynkin hT (C.localizedGaussianField H ε (4*n+3))
    (spatialSmoothCutoff n) (spatialSmoothCutoff_smooth n) 1 B hB hA
    (hg.mono (fun t ht=>ht.1)) P hM (2*((n:ℝ)+1)) hzero t
  have hstart : planarPathMarginal d.T hT.le P 0=spatialGaussianSmoothedLaw μ₀ ε :=
    (planarPathMarginal_of_mem d.T hT.le P ⟨0,le_rfl,hT.le⟩).trans hinit
  rw [hstart] at he
  refine he.trans (congrArg (fun z:ℝ=>(∫z,spatialSmoothCutoff n z
    ∂(spatialGaussianSmoothedLaw μ₀ ε:Measure (ℝ×ℝ)))+z) ?_)
  apply integral_congr_ae
  filter_upwards [planarKilledOccupation_time_mem d.T hT.le P (2*((n:ℝ)+1)) t] with w hw
  exact C.localizedGaussianGenerator_eq_on_test H ε (4*n+3) (spatialSmoothCutoff n)
    hsupp w.1 ⟨hw.1.le,hw.2.trans t.2.2⟩ w.2

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
