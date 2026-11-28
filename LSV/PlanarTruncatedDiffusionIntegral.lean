import LSV.PlanarPathBracketDensity
import LSV.LocalizedItoRepresentatives

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Construct the clipped diffusion integral on the original canonical path
space and against the original driver. The coefficient is merely Borel. -/
theorem exists_clipped_diffusion_path_integral
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T, ℝ×ℝ))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T, ℝ×ℝ) → ℝ)
    (hW : Martingale W
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) (P:Measure _))
    (hQ : Martingale (fun t u => (W t u)^2-t.1)
      (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) (P:Measure _))
    (hW2 : ∀ t, MemLp (W t) 2 (P:Measure _))
    (hWc : ∀ u, Continuous (W · u))
    (f : ℝ × (ℝ×ℝ) → ℝ) (hf : Measurable f)
    (K c : ℝ) (hK : 0 ≤ K) :
    ∃ J : C(Icc (0:ℝ) d.T, ℝ×ℝ) → C(Icc (0:ℝ) d.T, ℝ),
      Measurable J ∧
      Martingale (fun t u => J u t)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) (P:Measure _) ∧
      d.IsUniformGridItoIntegral hT.le (P:Measure _)
        (relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)) W
        (fun s u => Real.sqrt (clip K (f
          ((scalarTimeClamp d.T hT.le s).1,u (scalarTimeClamp d.T hT.le s)))+c))
        (fun t u => J u t) := by
  let ℱ := relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T)
  let U := fun (t : Icc (0:ℝ) d.T) (u : C(Icc (0:ℝ) d.T, ℝ×ℝ)) =>
    Real.sqrt (clip K (f (t.1,u t))+c)
  have hp : IsStronglyProgressive (planarNaturalPathFiltration d.T) U :=
    planarPathCoefficient_progressive d.T _
      ((((continuous_clip K).measurable.comp hf).add_const c).sqrt)
  have hpc : IsStronglyProgressive ℱ U := by
    intro t
    exact (hp t).mono (sup_le_sup le_rfl
      (MeasurableSpace.comap_mono
        (le_relativeCompletedFiltration (P:Measure _) (planarNaturalPathFiltration d.T) t)))
  obtain ⟨I, hIM, hI⟩ := d.exists_uniformGridItoIntegral_of_progressive
    hT (P:Measure _) ℱ W hW hQ hW2 U hpc (Real.sqrt (K+c))
    (Real.sqrt_nonneg _) (fun t u => by
      dsimp [U]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      have hb := (le_abs_self (clip K (f (t.1,u t)))).trans
        (clip_abs_le K (f (t.1,u t)) hK)
      linarith)
  obtain ⟨J, hJm, hJM, hJI⟩ := hI.exists_continuous_path_version
    (hT:=hT) hW hW2 hWc
  dsimp only [ℱ] at hJM hJI
  rw [relativeCompletedFiltration_idempotent] at hJM hJI
  exact ⟨J, hJm, hJM, hJI⟩

end OriginalLSVCoefficientValues
end
end LSV
