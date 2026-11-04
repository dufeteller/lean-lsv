import LSV.PlanarPathBracketDensity
import LSV.LocalizedGlobalBrownianReconstruction

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Both primitive conventions agree on the actual finite horizon. -/
theorem planar_primitive_eq_bracket (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (c : ℝ×(ℝ×ℝ)→ℝ) (t : Icc (0:ℝ) d.T) (f : C(Icc (0:ℝ) d.T,ℝ×ℝ)) :
    planarPathCoefficientIntegral c d.T hT t f=
      d.bracketDensityPrimitive (d.progressiveRealExtension hT (fun u f=>c (u.1,f u))) t f := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change c (s,f (scalarTimeClamp d.T hT s))=
    c ((scalarTimeClamp d.T hT s).1,f (scalarTimeClamp d.T hT s))
  rw [scalarTimeClamp_value d.T hT s ⟨hs.1.le,hs.2.trans t.2.2⟩]

/-- The positive repair leaves every diagonal compensator unchanged, on
every path. Ellipticity is only assumed almost everywhere in time. -/
theorem planar_positive_diagonal_actual (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (c : PlanarCoefficientField) (ε : ℝ) (hε : 0<ε)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤c.covariance 0 (s,z)*u^2+2*c.covariance 1 (s,z)*u*v+
        c.covariance 2 (s,z)*v^2) (i : Fin 2)
    (t : Icc (0:ℝ) d.T) (f : C(Icc (0:ℝ) d.T,ℝ×ℝ)) :
    c.pathCovariance d.T hT (if i=0 then 0 else 2) t f=
      d.bracketDensityPrimitive (d.progressiveRealExtension hT
        (fun u f=>c.positiveDiagonal ε i (u.1,f u))) t f := by
  rw [←d.planar_primitive_eq_bracket hT]
  apply integral_congr_ae
  filter_upwards [(c.normalized_covariance_actual ε hε hell).filter_mono ae_restrict_le] with s hs
  exact ((hs _).1 i).symm

/-- The mixed compensator is also preserved by the same normalized
correlation and the same two positive diagonal densities. -/
theorem planar_normalized_cross_actual (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (c : PlanarCoefficientField) (ε : ℝ) (hε : 0<ε)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤c.covariance 0 (s,z)*u^2+2*c.covariance 1 (s,z)*u*v+
        c.covariance 2 (s,z)*v^2)
    (t : Icc (0:ℝ) d.T) (f : C(Icc (0:ℝ) d.T,ℝ×ℝ)) :
    c.pathCovariance d.T hT 1 t f=
      d.bracketDensityPrimitive (d.progressiveRealExtension hT (fun u f=>
        c.normalizedCorrelation ε (u.1,f u)*Real.sqrt (c.positiveDiagonal ε 0 (u.1,f u))*
          Real.sqrt (c.positiveDiagonal ε 1 (u.1,f u)))) t f := by
  rw [←d.planar_primitive_eq_bracket hT
    (fun w=>c.normalizedCorrelation ε w*Real.sqrt (c.positiveDiagonal ε 0 w)*
      Real.sqrt (c.positiveDiagonal ε 1 w))]
  apply integral_congr_ae
  filter_upwards [(c.normalized_covariance_actual ε hε hell).filter_mono ae_restrict_le] with s hs
  exact (hs _).2.symm

/-- A genuine positive local bracket driver built from one of the actual
compensated coordinate martingales. No stochastic integral or Brownian motion
is an input. The original LSV record supplies only the horizon to the existing
integration infrastructure. -/
def planarPathPositiveDriver (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    [Fact ((0:ℝ)≤d.T)] (c : PlanarCoefficientField) (ε K : ℝ) (L : ℝ≥0)
    (hε : 0<ε) (hK : 0≤K)
    (hbd : ∀ᵐs∂volume,∀i z,‖c.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖c.covariance i (s,z)‖≤K)
    (hLc : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>c.covariance i (s,z)))
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤c.covariance 0 (s,z)*u^2+2*c.covariance 1 (s,z)*u*v+
        c.covariance 2 (s,z)*v^2)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (i : Fin 2)
    (hM : Martingale (c.pathCompensated d.T hT.le i)
      (planarNaturalPathFiltration d.T) (P:Measure _))
    (hQ : Martingale (c.pathProductCompensated d.T hT.le i i (if i=0 then 0 else 2))
      (planarNaturalPathFiltration d.T) (P:Measure _)) :
    d.PositiveLocalBracketDriver hT (P:Measure _) (planarNaturalPathFiltration d.T) where
  driver:=c.pathCompensated d.T hT.le i
  compensator:=c.pathCovariance d.T hT.le (if i=0 then 0 else 2)
  density:=fun t f=>c.positiveDiagonal ε i (t.1,f t)
  driver_continuous:=c.pathCompensated_continuous_time K hK hbd d.T hT.le i
  driver_zero:=c.pathCompensated_zero d.T hT.le i
  compensator_adapted:=by
    intro t
    exact planarPathPast_stronglyMeasurable t _
      (c.pathCovariance_continuous K L hbc hLc d.T hT.le _ t)
      (c.pathCovariance_past d.T hT.le _ t)
  compensator_continuous:=c.pathCovariance_continuous_time K hK hbc d.T hT.le _
  compensator_monotone:=by
    intro f s t hst
    apply setIntegral_mono_set
      (planarPathCoefficientIntegral_integrable _ (c.covariance_measurable _) K
        (hbc.mono (fun s hs=>hs _)) d.T hT.le t f)
    · filter_upwards [(c.normalized_covariance_actual ε hε hell).filter_mono ae_restrict_le] with u hu
      rw [←(hu _).1 i]
      exact (c.positiveDiagonal_positive ε hε i _).le
    · exact ae_of_all _ (fun u hu=>⟨hu.1,hu.2.trans hst⟩)
  compensator_zero:=c.pathCovariance_zero d.T hT.le _
  driver_local:=ProbabilityTheory.Locally.of_prop hM
  square_local:=ProbabilityTheory.Locally.of_prop (by
    change Martingale (fun t f=>c.pathCompensated d.T hT.le i t f*
      c.pathCompensated d.T hT.le i t f-c.pathCovariance d.T hT.le (if i=0 then 0 else 2) t f) _ _ at hQ
    simpa only [pow_two] using hQ)
  density_progressive:=planarPathCoefficient_progressive d.T _ (c.positiveDiagonal_measurable ε i)
  density_positive:=fun t f=>c.positiveDiagonal_positive ε hε i (t.1,f t)
  density_path_integrable:=by
    apply ae_of_all
    intro f
    have hi:=planarPathCoefficientIntegral_integrable _
      (c.covariance_measurable (if i=0 then 0 else 2)) K
      (hbc.mono (fun s hs=>hs _)) d.T hT.le d.T f
    apply hi.congr
    filter_upwards [(c.normalized_covariance_actual ε hε hell).filter_mono ae_restrict_le,
      ae_restrict_mem measurableSet_Ioc] with s hs hsT
    change c.covariance (if i=0 then 0 else 2) (s,f (scalarTimeClamp d.T hT.le s))=
      c.positiveDiagonal ε i ((scalarTimeClamp d.T hT.le s).1,f (scalarTimeClamp d.T hT.le s))
    rw [scalarTimeClamp_value d.T hT.le s ⟨hsT.1.le,hsT.2⟩]
    exact ((hs _).1 i).symm
  compensator_actual:=ae_of_all _ (fun f t=>d.planar_positive_diagonal_actual hT.le c ε hε hell i t f)

end OriginalLSVCoefficientValues
end
end LSV
