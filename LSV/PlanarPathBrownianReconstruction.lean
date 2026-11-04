import LSV.PlanarPathPositiveDrivers

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The five genuine martingales on the same canonical planar path space
produce the Brownian pair and inverse stochastic integrals there. The positive
diagonals only repair time-null coefficient sections; their exact equality
with the original compensator is proved in `planar_positive_diagonal_actual`.
No weak equation, occupation law, or martingale existence is inferred here:
the five martingale statements are the explicit input to this reconstruction. -/
theorem planar_path_martingales_brownian_reconstruction
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) [Fact ((0:ℝ)≤d.T)]
    (c : PlanarCoefficientField) (ε K : ℝ) (L : ℝ≥0) (hε : 0<ε) (hK : 0≤K)
    (hbd : ∀ᵐs∂volume,∀i z,‖c.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖c.covariance i (s,z)‖≤K)
    (hLc : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>c.covariance i (s,z)))
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤c.covariance 0 (s,z)*u^2+2*c.covariance 1 (s,z)*u*v+
        c.covariance 2 (s,z)*v^2)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hM : ∀i,Martingale (c.pathCompensated d.T hT.le i)
      (planarNaturalPathFiltration d.T) (P:Measure _))
    (hQ0 : Martingale (c.pathProductCompensated d.T hT.le 0 0 0)
      (planarNaturalPathFiltration d.T) (P:Measure _))
    (hQ1 : Martingale (c.pathProductCompensated d.T hT.le 0 1 1)
      (planarNaturalPathFiltration d.T) (P:Measure _))
    (hQ2 : Martingale (c.pathProductCompensated d.T hT.le 1 1 2)
      (planarNaturalPathFiltration d.T) (P:Measure _)) :
    ∃W B I J:C(Icc (0:ℝ) d.T,ℝ×ℝ)→C(Icc (0:ℝ) d.T,ℝ),
      FiniteHorizonBrownian d.T hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
        (fun t f=>W f t) ∧
      FiniteHorizonBrownian d.T hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
        (fun t f=>B f t) ∧
      Martingale (fun t f=>W f t*B f t-d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le (fun u f=>c.normalizedCorrelation ε (u.1,f u))) t f)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) (P:Measure _) ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
        (fun t f=>W f t) (d.progressiveRealExtension hT.le
          (fun t f=>Real.sqrt (c.positiveDiagonal ε 0 (t.1,f t)))) I ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
        (fun t f=>B f t) (d.progressiveRealExtension hT.le
          (fun t f=>Real.sqrt (c.positiveDiagonal ε 1 (t.1,f t)))) J ∧
      (∀ᵐf∂(P:Measure _),∀t,
        I f t=c.pathCompensated d.T hT.le 0 t f ∧
        J f t=c.pathCompensated d.T hT.le 1 t f) := by
  let DL:=d.planarPathPositiveDriver hT c ε K L hε hK hbd hbc hLc hell P 0 (hM 0) hQ0
  let DR:=d.planarPathPositiveDriver hT c ε K L hε hK hbd hbc hLc hell P 1 (hM 1) hQ2
  let ρ:=fun (t:Icc (0:ℝ) d.T) (f:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>c.normalizedCorrelation ε (t.1,f t)
  have hρ:IsStronglyProgressive (planarNaturalPathFiltration d.T) ρ:=
    planarPathCoefficient_progressive d.T _ (c.normalizedCorrelation_measurable ε)
  have hρb:∀t f,|ρ t f|≤1:=fun t f=>c.normalizedCorrelation_bound ε (t.1,f t)
  have he:∀ᵐf∂(P:Measure _),∀t,c.pathCovariance d.T hT.le 1 t f=
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le
        (fun u f=>ρ u f*Real.sqrt (DL.density u f)*Real.sqrt (DR.density u f))) t f:=
    ae_of_all _ (fun f t=>d.planar_normalized_cross_actual hT.le c ε hε hell t f)
  have hC:ProbabilityTheory.Locally (fun X=>Martingale X (planarNaturalPathFiltration d.T) (P:Measure _))
      (planarNaturalPathFiltration d.T)
      (fun t f=>DL.driver t f*DR.driver t f-c.pathCovariance d.T hT.le 1 t f) (P:Measure _) :=
    ProbabilityTheory.Locally.of_prop hQ1
  exact d.local_drivers_exists_global_brownian_reconstruction hT (P:Measure _)
    (planarNaturalPathFiltration d.T) DL DR (c.pathCovariance d.T hT.le 1) ρ
    (c.pathCovariance_continuous_time K hK hbc d.T hT.le 1)
    (c.pathCovariance_zero d.T hT.le 1) hρ hρb he hC

end OriginalLSVCoefficientValues
end
end LSV
