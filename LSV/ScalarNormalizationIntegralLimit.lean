import LSV.ScalarNormalizationPartitionEnergy
import LSV.L2IntegralCompletion

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

def scalarNormalizationTerminalIntegral (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (n : ℕ) : C(Icc (0:ℝ) d.T,ℝ) → ℝ :=
  elementaryMartingaleIntegral (d.scalarPathCompensated hT) (d.scalarNormalizationGrid hT n)
    (d.scalarNormalizationStep (d.scalarNormalizationGrid hT n)) (n+1)

theorem scalarNormalizationTerminalIntegral_memLp_two
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hM2 : ∀ t,MemLp (d.scalarPathCompensated hT t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (n : ℕ) : MemLp (d.scalarNormalizationTerminalIntegral hT n) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
  exact elementaryMartingaleIntegral_memLp_two _ _ hM2 _ _ (n+1)
    (fun k _ => ((d.scalarNormalizationStep_adapted (d.scalarNormalizationGrid hT n) k).mono
      ((scalarNaturalPathFiltration d.T).le _)).aestronglyMeasurable)
    ((Real.sqrt d.amin)⁻¹) (fun k _ => d.scalarNormalizationStep_bound _ k)

/-- Isometry between terminal integrals on different concrete grids. The
right-hand side is the bracket energy of their actual time fields. -/
theorem scalarNormalizationTerminalIntegral_difference_isometry
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hM : Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hQ : Martingale (d.scalarPathSquareCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hM2 : ∀ t,MemLp (d.scalarPathCompensated hT.le t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (n m : ℕ) :
    (∫ z,(d.scalarNormalizationTerminalIntegral hT.le n z-d.scalarNormalizationTerminalIntegral hT.le m z)^2 ∂(P:Measure _))=
      ∫ z,(∫ t in Ioc 0 d.T,d.scalarNormalizationCrossEnergy hT.le n m t z) ∂(P:Measure _) := by
  let l := (n+1)*(m+1)-1
  let τ := d.scalarNormalizationGrid hT.le l
  let H := d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le n)
  let G := d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le m)
  let C := (Real.sqrt d.amin)⁻¹
  have hC : 0≤C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hQ' : Martingale (fun t z => (d.scalarPathCompensated hT.le t z)^2-d.scalarPathBracket hT.le t z)
      (scalarNaturalPathFiltration d.T) (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := by
    have he : d.scalarPathSquareCompensated hT.le=
        (fun t z => (d.scalarPathCompensated hT.le t z)^2-d.scalarPathBracket hT.le t z) := by
      funext t z
      rfl
    rw [← he]
    exact hQ
  have hgN (k : ℕ) : τ (k*(m+1))=d.scalarNormalizationGrid hT.le n k :=
    d.scalarNormalizationGrid_refine hT.le n (m+1) (Nat.succ_pos _) k
  have hgM (k : ℕ) : τ (k*(n+1))=d.scalarNormalizationGrid hT.le m k := by
    have he : l=(m+1)*(n+1)-1 := by dsimp [l]; rw [Nat.mul_comm]
    dsimp [τ]
    rw [he]
    exact d.scalarNormalizationGrid_refine hT.le m (n+1) (Nat.succ_pos _) k
  have hH (k : ℕ) : StronglyMeasurable[scalarNaturalPathFiltration d.T (τ (k*(m+1)))] (H k) := by
    rw [hgN]
    exact d.scalarNormalizationStep_adapted _ k
  have hG (k : ℕ) : StronglyMeasurable[scalarNaturalPathFiltration d.T (τ (k*(n+1)))] (G k) := by
    rw [hgM]
    exact d.scalarNormalizationStep_adapted _ k
  have hi := elementaryMartingaleIntegral_refined_difference_isometry (P:Measure C(Icc (0:ℝ) d.T,ℝ))
    (scalarNaturalPathFiltration d.T) (d.scalarPathCompensated hT.le) (d.scalarPathBracket hT.le)
    hM hQ' hM2 τ (d.scalarNormalizationGrid_monotone hT l) H G (n+1) (m+1) (m+1) (n+1)
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.mul_comm _ _) hH hG C C hC hC
    (d.scalarNormalizationStep_bound _) (d.scalarNormalizationStep_bound _)
  simp_rw [hgN,hgM] at hi
  change (∫ z,(elementaryMartingaleIntegral _ _ H (n+1) z-
    elementaryMartingaleIntegral _ _ G (m+1) z)^2 ∂(P:Measure _))=_
  rw [hi]
  have hint (j : ℕ) : Integrable (fun z => (H (j/(m+1)) z-G (j/(n+1)) z)^2*
      (d.scalarPathBracket hT.le (τ (j+1)) z-d.scalarPathBracket hT.le (τ j) z)) (P:Measure _) := by
    have hA (t) := martingale_compensator_integrable (P:Measure C(Icc (0:ℝ) d.T,ℝ)) (scalarNaturalPathFiltration d.T)
      (d.scalarPathCompensated hT.le) (d.scalarPathBracket hT.le) hM2 hQ' t
    have hcoef : AEStronglyMeasurable (fun z => (H (j/(m+1)) z-G (j/(n+1)) z)^2)
        (P:Measure C(Icc (0:ℝ) d.T,ℝ)) := (((hH (j/(m+1))).mono ((scalarNaturalPathFiltration d.T).le _)).sub
      ((hG (j/(n+1))).mono ((scalarNaturalPathFiltration d.T).le _))).aestronglyMeasurable.pow 2
    apply ((hA _).sub (hA _)).bdd_mul (c := (C+C)^2) hcoef
    apply ae_of_all
    intro z
    have h := (abs_sub (H (j/(m+1)) z) (G (j/(n+1)) z)).trans
      (add_le_add (d.scalarNormalizationStep_bound _ _ z) (d.scalarNormalizationStep_bound _ _ z))
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    change |(H (j/(m+1)) z-G (j/(n+1)) z)^2| ≤ (C+C)^2
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using hs
  rw [← integral_finsetSum _ (fun j _ => hint j)]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => d.scalarNormalization_partition_energy hT n m z)

/-- Actual terminal normalization integrals have an L2 limit. Cauchy
estimates are deduced from the concrete fields, not supplied as a premise. -/
theorem scalarNormalizationTerminalIntegral_exists_L2_limit
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ᵐ r ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (r,x)))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hM : Martingale (d.scalarPathCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hQ : Martingale (d.scalarPathSquareCompensated hT.le) (scalarNaturalPathFiltration d.T) (P:Measure _))
    (hM2 : ∀ t,MemLp (d.scalarPathCompensated hT.le t) 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ))) :
    ∃ Y : Lp ℝ 2 (P:Measure C(Icc (0:ℝ) d.T,ℝ)),
      Tendsto (fun n => (d.scalarNormalizationTerminalIntegral_memLp_two hT.le P hM2 n).toLp
        (d.scalarNormalizationTerminalIntegral hT.le n)) atTop (𝓝 Y) ∧
      Tendsto (fun n => ∫ z,(d.scalarNormalizationTerminalIntegral hT.le n z-Y z)^2 ∂(P:Measure _)) atTop (𝓝 0) := by
  apply exists_L2_limit_of_square_cauchy _ _ (d.scalarNormalizationTerminalIntegral_memLp_two hT.le P hM2)
  intro ε hε
  obtain ⟨N,hN⟩ := d.scalarNormalizationCrossEnergy_cauchy hT L hL P ε hε
  refine ⟨N,fun n hn m hm => ?_⟩
  rw [d.scalarNormalizationTerminalIntegral_difference_isometry hT P hM hQ hM2 n m]
  exact hN n hn m hm

end OriginalLSVCoefficientValues
end
end LSV
