import LSV.PlanarPathBrownianReconstruction
import LSV.LocalizedItoIntegrandCongruence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV
noncomputable section

/-- Correlation associated with the original planar covariance entries.
Values on exceptional time sections do not affect its primitive. -/
def planarCovarianceCorrelation (c : PlanarCoefficientField) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  c.covariance 1 w/(Real.sqrt (c.covariance 0 w)*Real.sqrt (c.covariance 2 w))

theorem planarCovarianceCorrelation_measurable (c : PlanarCoefficientField) :
    Measurable (planarCovarianceCorrelation c) :=
  (c.covariance_measurable 1).div ((c.covariance_measurable 0).sqrt.mul
    (c.covariance_measurable 2).sqrt)

theorem planar_normalizedCorrelation_eq_original (c : PlanarCoefficientField)
    (ε : ℝ) (hε : 0<ε)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤c.covariance 0 (s,z)*u^2+2*c.covariance 1 (s,z)*u*v+
        c.covariance 2 (s,z)*v^2) :
    ∀ᵐs∂volume,∀z,c.normalizedCorrelation ε (s,z)=planarCovarianceCorrelation c (s,z) := by
  filter_upwards [hell] with s hs
  intro z
  obtain ⟨hA,hE,hρ⟩:=planar_elliptic_correlation _ _ _ ε hε (hs z)
  simp only [PlanarCoefficientField.normalizedCorrelation,PlanarCoefficientField.positiveDiagonal,
    planarCovarianceCorrelation,ite_true,show ¬(1:Fin 2)=0 by decide,ite_false,
    max_eq_right hA,max_eq_right hE,min_eq_right (abs_le.mp hρ).2,max_eq_right (abs_le.mp hρ).1]

namespace OriginalLSVCoefficientValues

/-- A weak SDE on the given canonical path law, with the actual Borel drift
and covariance entries. Integrals mean completed, localized elementary sums;
the stochastic equality holds simultaneously at every time on one full event.
The two Brownian motions can have a random correlation. -/
def HasPlanarBrownianPathSDE (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (c : PlanarCoefficientField) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) : Prop :=
  ∃W B I J:C(Icc (0:ℝ) d.T,ℝ×ℝ)→C(Icc (0:ℝ) d.T,ℝ),
    FiniteHorizonBrownian d.T hT (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) (fun t f=>W f t) ∧
    FiniteHorizonBrownian d.T hT (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) (fun t f=>B f t) ∧
    Martingale (fun t f=>W f t*B f t-
      planarPathCoefficientIntegral (planarCovarianceCorrelation c) d.T hT t f)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) (P:Measure _) ∧
    d.IsContinuousLocalUnitClockItoIntegral hT (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
      (fun t f=>W f t) (fun s f=>Real.sqrt (c.covariance 0 (s,f (scalarTimeClamp d.T hT s)))) I ∧
    d.IsContinuousLocalUnitClockItoIntegral hT (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
      (fun t f=>B f t) (fun s f=>Real.sqrt (c.covariance 2 (s,f (scalarTimeClamp d.T hT s)))) J ∧
    (∀ᵐf∂(P:Measure _),∀t : Icc (0:ℝ) d.T,
      f t=((f ⟨0,⟨le_rfl,hT⟩⟩).1+planarPathCoefficientIntegral (c.drift 0) d.T hT t f+I f t,
        (f ⟨0,⟨le_rfl,hT⟩⟩).2+planarPathCoefficientIntegral (c.drift 1) d.T hT t f+J f t))

/-- No corrected coefficient remains in the SDE conclusion. The repaired
positive roots are replaced in the actual integral certificates using equality
almost everywhere in time for every path. -/
theorem planar_path_martingales_original_sde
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
    d.HasPlanarBrownianPathSDE hT.le c P := by
  obtain ⟨W,B,I,J,hW,hB,hWB,hI,hJ,hIJ⟩:=d.planar_path_martingales_brownian_reconstruction
    hT c ε K L hε hK hbd hbc hLc hell P hM hQ0 hQ1 hQ2
  have hEq (i : Fin 2) (f : C(Icc (0:ℝ) d.T,ℝ×ℝ)) :
      (fun s=>d.progressiveRealExtension hT.le
        (fun t f=>Real.sqrt (c.positiveDiagonal ε i (t.1,f t))) s f)=ᵐ[volume.restrict (Ioc 0 d.T)]
      (fun s=>Real.sqrt (c.covariance (if i=0 then 0 else 2) (s,f (scalarTimeClamp d.T hT.le s)))) := by
    filter_upwards [(c.normalized_covariance_actual ε hε hell).filter_mono ae_restrict_le,
      ae_restrict_mem measurableSet_Ioc] with s hs hsT
    change Real.sqrt (c.positiveDiagonal ε i
      ((scalarTimeClamp d.T hT.le s).1,f (scalarTimeClamp d.T hT.le s)))=_
    rw [scalarTimeClamp_value d.T hT.le s ⟨hsT.1.le,hsT.2⟩,(hs _).1 i]
  have hMeas (k : Fin 3) : Measurable (fun w:ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ)=>
      Real.sqrt (c.covariance k (w.1,w.2 (scalarTimeClamp d.T hT.le w.1)))) :=
    ((c.covariance_measurable k).comp (measurable_fst.prodMk (by fun_prop))).sqrt
  have hCorr : (fun (t:Icc (0:ℝ) d.T) (f:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun u f=>c.normalizedCorrelation ε (u.1,f u))) t f)=
      (fun (t:Icc (0:ℝ) d.T) (f:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>
        planarPathCoefficientIntegral (planarCovarianceCorrelation c) d.T hT.le t f):=by
    funext t f
    rw [←d.planar_primitive_eq_bracket hT.le (c.normalizedCorrelation ε)]
    apply integral_congr_ae
    filter_upwards [(planar_normalizedCorrelation_eq_original c ε hε hell).filter_mono ae_restrict_le] with s hs
    exact hs _
  simp_rw [show ∀t f,d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun u f=>c.normalizedCorrelation ε (u.1,f u))) t f=
      planarPathCoefficientIntegral (planarCovarianceCorrelation c) d.T hT.le t f from
        fun t f=>congrFun (congrFun hCorr t) f] at hWB
  refine ⟨W,B,I,J,hW,hB,hWB,hI.congr_integrand_time_ae (hMeas 0) (hEq 0),
    hJ.congr_integrand_time_ae (hMeas 2) (hEq 1),?_⟩
  filter_upwards [hIJ] with f hf
  intro t
  apply Prod.ext
  · have he:=(hf t).1
    simp only [PlanarCoefficientField.pathCompensated,planarPathCoordinate,ite_true] at he
    change (f t).1=(f ⟨0,⟨le_rfl,hT.le⟩⟩).1+
      planarPathCoefficientIntegral (c.drift 0) d.T hT.le t f+I f t
    linarith
  · have he:=(hf t).2
    simp only [PlanarCoefficientField.pathCompensated,planarPathCoordinate,
      show ¬(1:Fin 2)=0 by decide,ite_false] at he
    change (f t).2=(f ⟨0,⟨le_rfl,hT.le⟩⟩).2+
      planarPathCoefficientIntegral (c.drift 1) d.T hT.le t f+J f t
    linarith

end OriginalLSVCoefficientValues
end
end LSV
