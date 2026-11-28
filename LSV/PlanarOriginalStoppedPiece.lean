import LSV.PlanarStoppedDiffusionIntegral
import LSV.LocalizedPieceIntegrandCongruence
import LSV.PlanarStoppedEnergyOccupation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Construct the stopped piece for the raw coefficient already appearing
in the SDE, removing the auxiliary repair on exceptional time sections.
Its equality with the existing local integral is simultaneous in time. -/
theorem planar_exists_original_stopped_piece
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (W I : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ))
    (hW : FiniteHorizonBrownian d.T hT.le (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
      (fun t u=>W u t))
    (f : ℝ × (ℝ×ℝ) → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0≤K) (hb : ∀ᵐs∂volume, ∀z, |f (s,z)|≤K)
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
      (fun t u=>W u t)
      (fun s u=>Real.sqrt (f (s,u (scalarTimeClamp d.T hT.le s)))) I)
    (R : ℝ) :
    ∃ A : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ),
      d.LocalizedBracketIntegralPiece hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
        (fun t u=>W u t) (fun s u=>Real.sqrt (f (s,u (scalarTimeClamp d.T hT.le s))))
        (fun _ _=>1) (planarPathExit d.T hT.le R) A ∧
      (∀ᵐu∂(P:Measure _), ∀t, I u (min t (planarPathExit d.T hT.le R u))=A u t) := by
  let ℱ := relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)
  let U := fun (t : Icc (0:ℝ) d.T) (u : C(Icc (0:ℝ) d.T,ℝ×ℝ)) =>
    Real.sqrt (clip K (f (t.1,u t)))
  have hp : IsStronglyProgressive (planarNaturalPathFiltration d.T) U :=
    planarPathCoefficient_progressive d.T _ (((continuous_clip K).measurable.comp hf).sqrt)
  have hU : IsStronglyProgressive ℱ U := by
    intro t
    exact (hp t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (le_relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T) t)))
  have he : ∀u, (fun s=>d.progressiveRealExtension hT.le U s u) =ᵐ[
      volume.restrict (Ioc 0 d.T)] (fun s=>Real.sqrt (f (s,u (scalarTimeClamp d.T hT.le s)))) := by
    intro u
    filter_upwards [hb.filter_mono ae_restrict_le,ae_restrict_mem measurableSet_Ioc] with s hs ht
    change Real.sqrt (clip K (f ((scalarTimeClamp d.T hT.le s).1,u (scalarTimeClamp d.T hT.le s)))) = _
    rw [scalarTimeClamp_value d.T hT.le s ⟨ht.1.le,ht.2⟩,clip_eq K _ (hs _)]
  have hIr := hI.congr_integrand_time_ae
    (d.progressiveRealExtension_measurable hT.le ℱ U hU) (fun u=>(he u).symm)
  have hτ : IsStoppingTime ℱ (fun u =>
      (planarPathExit d.T hT.le R u : WithTop (Icc (0:ℝ) d.T))) := by
    intro t
    exact le_relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T) t _
      (planarPathExit_isStoppingTime d.T hT.le R t)
  obtain ⟨A,hA⟩ := d.unitClock_exists_stopped_piece hT (P:Measure _) ℱ
    (relativeCompletedFiltration_idempotent (P:Measure _) (planarNaturalPathFiltration d.T))
    (fun t u=>W u t) U hW.martingale hW.square_martingale hW.memLp_two
    (fun u=>(W u).continuous) hU (Real.sqrt K) (Real.sqrt_nonneg _) (fun t u=>by
      dsimp [U]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (clip_abs_le K _ hK))) _ hτ
  have hraw : Measurable (fun w : ℝ×C(Icc (0:ℝ) d.T,ℝ×ℝ) =>
      Real.sqrt (f (w.1,w.2 (scalarTimeClamp d.T hT.le w.1)))) :=
    hf.sqrt.comp (measurable_fst.prodMk (by fun_prop))
  exact ⟨A,hA.congr_integrand_time_ae hraw he,
    hIr.eq_stopped_piece (hT:=hT) hA hτ hW.martingale hW.square_martingale
      hW.memLp_two (fun u=>(W u).continuous) hU⟩

/-- Construct the truncated piece directly at the spatial exit, for any
bounded Borel diffusion coefficient, against the same Brownian path. -/
theorem planar_exists_bounded_stopped_piece
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (W : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ))
    (hW : FiniteHorizonBrownian d.T hT.le (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
      (fun t u=>W u t))
    (g : ℝ × (ℝ×ℝ) → ℝ) (hg : Measurable g)
    (D : ℝ) (hD : 0≤D) (hb : ∀w, |g w|≤D) (R : ℝ) :
    ∃ B : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ),
      d.LocalizedBracketIntegralPiece hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
        (fun t u=>W u t) (fun s u=>g (s,u (scalarTimeClamp d.T hT.le s)))
        (fun _ _=>1) (planarPathExit d.T hT.le R) B := by
  let ℱ := relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)
  let U := fun (t : Icc (0:ℝ) d.T) (u : C(Icc (0:ℝ) d.T,ℝ×ℝ)) => g (t.1,u t)
  have hp : IsStronglyProgressive (planarNaturalPathFiltration d.T) U :=
    planarPathCoefficient_progressive d.T g hg
  have hU : IsStronglyProgressive ℱ U := by
    intro t
    exact (hp t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (le_relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T) t)))
  have hτ : IsStoppingTime ℱ (fun u =>
      (planarPathExit d.T hT.le R u : WithTop (Icc (0:ℝ) d.T))) := by
    intro t
    exact le_relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T) t _
      (planarPathExit_isStoppingTime d.T hT.le R t)
  obtain ⟨B,hB⟩ := d.unitClock_exists_stopped_piece hT (P:Measure _) ℱ
    (relativeCompletedFiltration_idempotent (P:Measure _) (planarNaturalPathFiltration d.T))
    (fun t u=>W u t) U hW.martingale hW.square_martingale hW.memLp_two
    (fun u=>(W u).continuous) hU D hD (fun t u=>hb (t.1,u t)) _ hτ
  refine ⟨B,hB.congr_integrand_time_ae
    (hg.comp (measurable_fst.prodMk (by fun_prop))) ?_⟩
  intro u
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change g ((scalarTimeClamp d.T hT.le s).1,u (scalarTimeClamp d.T hT.le s)) = _
  rw [scalarTimeClamp_value d.T hT.le s ⟨hs.1.le,hs.2⟩]

/-- Construct the truncated integral and control the original stopped SDE
integral directly. No integral pieces or residual identity are premises. -/
theorem planar_local_diffusion_residual_bound
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (W I : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ))
    (hW : FiniteHorizonBrownian d.T hT.le (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
      (fun t u=>W u t))
    (f : ℝ × (ℝ×ℝ) → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0≤M) (hb : ∀ᵐs∂volume, ∀z, |f (s,z)|≤M)
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le (P:Measure _)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
      (fun t u=>W u t)
      (fun s u=>Real.sqrt (f (s,u (scalarTimeClamp d.T hT.le s)))) I)
    (R K c : ℝ) (hK : 0≤K)
    (hocc : Integrable (fun w => (Real.sqrt (f w)-Real.sqrt (clip K (f w-c)+c))^2)
      (planarKilledOccupation d.T hT.le P R ⟨d.T,hT.le,le_rfl⟩)) :
    ∃ B : C(Icc (0:ℝ) d.T,ℝ×ℝ) → C(Icc (0:ℝ) d.T,ℝ),
      d.LocalizedBracketIntegralPiece hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T))
        (fun t u=>W u t)
        (fun s u=>Real.sqrt (clip K (f (s,u (scalarTimeClamp d.T hT.le s))-c)+c))
        (fun _ _=>1) (planarPathExit d.T hT.le R) B ∧
      Integrable (fun u=>‖scalarStoppedPath (planarPathExit d.T hT.le R u) (I u)-B u‖^2) (P:Measure _) ∧
      (∫u, ‖scalarStoppedPath (planarPathExit d.T hT.le R u) (I u)-B u‖^2 ∂(P:Measure _)) ≤
        4*(∫w, (Real.sqrt (f w)-Real.sqrt (clip K (f w-c)+c))^2
          ∂planarKilledOccupation d.T hT.le P R ⟨d.T,hT.le,le_rfl⟩) := by
  obtain ⟨A,hA,he⟩ := d.planar_exists_original_stopped_piece hT P W I hW f hf M hM hb hI R
  let g := fun w => Real.sqrt (clip K (f w-c)+c)
  have hg : Measurable g :=
    (((continuous_clip K).measurable.comp (hf.sub_const c)).add_const c).sqrt
  obtain ⟨B,hB⟩ := d.planar_exists_bounded_stopped_piece hT P W hW g hg
    (Real.sqrt (K+c)) (Real.sqrt_nonneg _) (fun w => by
      dsimp [g]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      have hh := (le_abs_self (clip K (f w-c))).trans (clip_abs_le K (f w-c) hK)
      linarith) R
  obtain ⟨hi,hmax⟩ := d.planar_integral_pieces_residual_occupation hT P R (fun t u=>W u t)
    (fun w=>Real.sqrt (f w)) g hf.sqrt hg A B hA hB hocc
  have hn : (fun u=>‖A u-B u‖^2)=ᵐ[(P:Measure _)]
      (fun u=>‖scalarStoppedPath (planarPathExit d.T hT.le R u) (I u)-B u‖^2) := by
    filter_upwards [he] with u hu
    have heq : scalarStoppedPath (planarPathExit d.T hT.le R u) (I u)=A u := by
      apply ContinuousMap.ext
      intro t
      exact hu t
    rw [heq]
  exact ⟨B,hB,hi.congr hn,(integral_congr_ae hn).symm.trans_le hmax⟩

end OriginalLSVCoefficientValues
end
end LSV
