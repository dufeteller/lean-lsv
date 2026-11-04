import LSV.ScalarNormalizedMartingaleLimit
import LSV.ElementaryIntegralComposition

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Reciprocal normalization on a predictable grid. On a nonempty cell this
is the square root of the actual temporal average of the original variance. -/
def scalarDenormalizationStep (d : OriginalLSVCoefficientValues)
    (τ : ℕ → Icc (0:ℝ) d.T) (k : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (d.scalarNormalizationStep τ k z)⁻¹

theorem scalarDenormalizationStep_adapted (d : OriginalLSVCoefficientValues)
    (τ : ℕ → Icc (0:ℝ) d.T) (k : ℕ) :
    StronglyMeasurable[scalarNaturalPathFiltration d.T (τ k)] (d.scalarDenormalizationStep τ k) :=
  ((d.scalarNormalizationStep_adapted τ k).measurable.inv).stronglyMeasurable

theorem scalarDenormalizationStep_bound (d : OriginalLSVCoefficientValues)
    (τ : ℕ → Icc (0:ℝ) d.T) (k : ℕ) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarDenormalizationStep τ k z|≤Real.sqrt d.amax := by
  unfold scalarDenormalizationStep scalarNormalizationStep
  split_ifs with hh
  · rw [inv_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (d.scalarEulerVariance_bounds _ _ hh (z (τ k))).2
  · simp

theorem scalarDenormalizationStep_reciprocal (d : OriginalLSVCoefficientValues)
    (τ : ℕ → Icc (0:ℝ) d.T) (k : ℕ) (hh : 0<(τ (k+1)).1-(τ k).1)
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarDenormalizationStep τ k z*d.scalarNormalizationStep τ k z=1 := by
  have hv : 0<d.scalarEulerVariance (τ k).1 ((τ (k+1)).1-(τ k).1) (z (τ k)) :=
    d.amin_pos.trans_le (d.scalarEulerVariance_bounds _ _ hh (z (τ k))).1
  simp [scalarDenormalizationStep,scalarNormalizationStep,hh,ne_of_gt (Real.sqrt_pos.mpr hv)]

/-- On every concrete approximation grid, integrating the reciprocal against
the elementary normalized process recovers the original compensated
coordinate exactly. Passage from these processes to W is not assumed here. -/
theorem scalarNormalizationIntegralProcess_terminal_inverse
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) (n : ℕ)
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    elementaryMartingaleIntegral (d.scalarNormalizationIntegralProcess hT.le n)
      (d.scalarNormalizationGrid hT.le n)
      (d.scalarDenormalizationStep (d.scalarNormalizationGrid hT.le n)) (n+1) z=
        d.scalarPathCompensated hT.le ⟨d.T,⟨hT.le,le_rfl⟩⟩ z := by
  have hrecip (k : ℕ) (hk : k<n+1) (z : C(Icc (0:ℝ) d.T,ℝ)) :
      d.scalarDenormalizationStep (d.scalarNormalizationGrid hT.le n) k z*
        d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le n) k z=1 := by
    apply d.scalarDenormalizationStep_reciprocal
    rw [d.scalarNormalizationGrid_cell hT n k hk]
    exact d.scalarEulerMesh_pos hT n
  have he := elementaryMartingaleIntegral_same_grid_inverse (d.scalarPathCompensated hT.le)
    (d.scalarNormalizationGrid hT.le n) (d.scalarNormalizationGrid_monotone hT n)
    (d.scalarNormalizationStep (d.scalarNormalizationGrid hT.le n))
    (d.scalarDenormalizationStep (d.scalarNormalizationGrid hT.le n)) (n+1) hrecip z
  have h0 : d.scalarNormalizationGrid hT.le n 0=⟨0,⟨le_rfl,hT.le⟩⟩ := by
    apply Subtype.ext
    rw [d.scalarNormalizationGrid_value hT n 0 (by omega)]
    simp
  rw [d.scalarNormalizationGrid_end hT n,h0,d.scalarPathCompensated_zero,sub_zero] at he
  exact he

end OriginalLSVCoefficientValues
end
end LSV
