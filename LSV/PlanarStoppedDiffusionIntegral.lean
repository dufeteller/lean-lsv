import LSV.LocalizedUnitClockIntegralUniqueness
import LSV.PlanarPathOriginalSDE
import LSV.FiniteHorizonBrownianMartingales
import LSV.PlanarPathExit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The local diffusion integral already carried by a canonical SDE has
a finite stopped-integral certificate at its spatial exit. Only the bound
of the fixed localized coefficient is used; exceptional time sections are
removed by the previously verified integrand congruence. -/
theorem planar_local_diffusion_integral_at_exit
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (W I : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ))
    (hW : FiniteHorizonBrownian d.T hT.le (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
      (fun t u => W u t))
    (f : ℝ × (ℝ×ℝ) → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0≤K) (hb : ∀ᵐs∂volume, ∀z, |f (s,z)|≤K)
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
      (fun t u => W u t)
      (fun s u => Real.sqrt (f (s,u (scalarTimeClamp d.T hT.le s)))) I)
    (R : ℝ) :
    d.IsFiniteBracketEnergyItoIntegral hT.le (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
      (fun t u => W u (min t (planarPathExit d.T hT.le R u)))
      (d.stoppedBracketDensity (fun _ _=>1) (planarPathExit d.T hT.le R))
      (d.progressiveRealExtension hT.le (fun t u => Real.sqrt (clip K (f (t.1,u t)))))
      (fun t u => I u (min t (planarPathExit d.T hT.le R u))) := by
  let ℱ := relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)
  let U := fun (t : Icc (0:ℝ) d.T) (u : C(Icc (0:ℝ) d.T,ℝ×ℝ)) =>
    Real.sqrt (clip K (f (t.1,u t)))
  have hp : IsStronglyProgressive (planarNaturalPathFiltration d.T) U :=
    planarPathCoefficient_progressive d.T _ (((continuous_clip K).measurable.comp hf).sqrt)
  have hU : IsStronglyProgressive ℱ U := by
    intro t
    exact (hp t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (le_relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T) t)))
  have hi := hI.congr_integrand_time_ae
    (d.progressiveRealExtension_measurable hT.le ℱ U hU) (fun u => by
      filter_upwards [hb.filter_mono ae_restrict_le, ae_restrict_mem measurableSet_Ioc] with s hs ht
      change Real.sqrt (f (s,u (scalarTimeClamp d.T hT.le s))) =
        Real.sqrt (clip K (f ((scalarTimeClamp d.T hT.le s).1,u (scalarTimeClamp d.T hT.le s))))
      rw [scalarTimeClamp_value d.T hT.le s ⟨ht.1.le,ht.2⟩, clip_eq K _ (hs _)])
  have hτ : IsStoppingTime ℱ (fun u =>
      (planarPathExit d.T hT.le R u : WithTop (Icc (0:ℝ) d.T))) := by
    intro t
    exact le_relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T) t _
      (planarPathExit_isStoppingTime d.T hT.le R t)
  apply hi.stopped_bounded (hT:=hT)
    (relativeCompletedFiltration_idempotent (P:Measure _) (planarNaturalPathFiltration d.T))
    hW.martingale hW.square_martingale hW.memLp_two (fun u => (W u).continuous)
    hU (Real.sqrt K) (Real.sqrt_nonneg _) ?_ _ hτ
  intro t u
  dsimp [U]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  exact (le_abs_self _).trans (clip_abs_le K _ hK)

/-- Both coordinates of an actual localized SDE retain finite integral
certificates at spatial exit, and their SDE equality holds simultaneously
at every stopped time. All objects come from the same original SDE law. -/
theorem HasPlanarBrownianPathSDE.stopped_certificates
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {c : PlanarCoefficientField}
    {P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)}
    (hS : d.HasPlanarBrownianPathSDE hT.le c P)
    (K : ℝ) (hK : 0≤K)
    (hb : ∀ᵐs∂volume, ∀i z, |c.covariance i (s,z)|≤K) (R : ℝ) :
    ∃ W B I J : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ),
      FiniteHorizonBrownian d.T hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) (fun t u=>W u t) ∧
      FiniteHorizonBrownian d.T hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) (fun t u=>B u t) ∧
      d.IsFiniteBracketEnergyItoIntegral hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
        (fun t u=>W u (min t (planarPathExit d.T hT.le R u)))
        (d.stoppedBracketDensity (fun _ _=>1) (planarPathExit d.T hT.le R))
        (d.progressiveRealExtension hT.le (fun t u=>Real.sqrt (clip K (c.covariance 0 (t.1,u t)))))
        (fun t u=>I u (min t (planarPathExit d.T hT.le R u))) ∧
      d.IsFiniteBracketEnergyItoIntegral hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
        (fun t u=>B u (min t (planarPathExit d.T hT.le R u)))
        (d.stoppedBracketDensity (fun _ _=>1) (planarPathExit d.T hT.le R))
        (d.progressiveRealExtension hT.le (fun t u=>Real.sqrt (clip K (c.covariance 2 (t.1,u t)))))
        (fun t u=>J u (min t (planarPathExit d.T hT.le R u))) ∧
      (∀ᵐu∂(P:Measure _), ∀t : Icc (0:ℝ) d.T,
        let v := min t (planarPathExit d.T hT.le R u)
        u v = ((u ⟨0,⟨le_rfl,hT.le⟩⟩).1+
          planarPathCoefficientIntegral (c.drift 0) d.T hT.le v u+I u v,
          (u ⟨0,⟨le_rfl,hT.le⟩⟩).2+
          planarPathCoefficientIntegral (c.drift 1) d.T hT.le v u+J u v)) := by
  obtain ⟨W,B,I,J,hW,hB,_,hI,hJ,he⟩ := hS
  refine ⟨W,B,I,J,hW,hB,?_,?_,?_⟩
  · exact d.planar_local_diffusion_integral_at_exit hT P W I hW
      (c.covariance 0) (c.covariance_measurable 0) K hK
      (hb.mono (fun _ h => h 0)) hI R
  · exact d.planar_local_diffusion_integral_at_exit hT P B J hB
      (c.covariance 2) (c.covariance_measurable 2) K hK
      (hb.mono (fun _ h => h 2)) hJ R
  · exact he.mono (fun u hu t => hu (min t (planarPathExit d.T hT.le R u)))

end OriginalLSVCoefficientValues
end
end LSV
