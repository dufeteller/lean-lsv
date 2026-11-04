import LSV.ScalarDrivenEulerMeasurable
import LSV.ScalarFrozenEulerConsistency
import LSV.UniformGridMeanSquareEstimates

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Coupled Euler path on the already constructed weak solution space. -/
def scalarCoupledEuler (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ) (n : ℕ) :=
  d.scalarDrivenEulerProcess hT n (fun z : C(Icc (0:ℝ) d.T,ℝ) => z ⟨0,⟨le_rfl,hT⟩⟩) W

def scalarCoupledVarianceDifference (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ) (n k : ℕ)
    (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  d.scalarDrivenEulerVariance hT n (fun z : C(Icc (0:ℝ) d.T,ℝ) => z ⟨0,⟨le_rfl,hT⟩⟩) W k z-
    d.scalarFrozenVariance hT n k z

def scalarCoupledDiffusionDifference (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ) (n k : ℕ)
    (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  d.scalarDrivenEulerDiffusion hT n (fun z : C(Icc (0:ℝ) d.T,ℝ) => z ⟨0,⟨le_rfl,hT⟩⟩) W k z-
    d.scalarDenormalizationStep (d.scalarNormalizationGrid hT n) k z

theorem scalarCoupledDifferences_bounds (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ) (n k : ℕ)
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarCoupledVarianceDifference hT.le W n k z|≤2*d.amax ∧
      |d.scalarCoupledDiffusionDifference hT.le W n k z|≤2*Real.sqrt d.amax := by
  have hv := d.scalarDrivenEulerVariance_bounds hT n (fun z : C(Icc (0:ℝ) d.T,ℝ) => z ⟨0,⟨le_rfl,hT.le⟩⟩) W k z
  have hb : |d.scalarDrivenEulerVariance hT.le n (fun z : C(Icc (0:ℝ) d.T,ℝ) => z ⟨0,⟨le_rfl,hT.le⟩⟩) W k z|≤d.amax := by
    rw [abs_of_nonneg (d.amin_pos.le.trans hv.1)]
    exact hv.2
  constructor
  · exact (abs_sub _ _).trans (by linarith [hb,d.scalarFrozenVariance_bound hT.le n k z])
  · have hs := d.scalarDrivenEulerDiffusion_bound hT n
      (fun z : C(Icc (0:ℝ) d.T,ℝ) => z ⟨0,⟨le_rfl,hT.le⟩⟩) W k z
    exact (abs_sub _ _).trans (by linarith [hs,
      d.scalarDenormalizationStep_bound (d.scalarNormalizationGrid hT.le n) k z])

theorem scalarCoupledDifferences_adapted (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hW : StronglyAdapted (scalarNaturalPathFiltration d.T) W) (n k : ℕ) :
    StronglyMeasurable[scalarNaturalPathFiltration d.T (d.scalarNormalizationGrid hT.le n k)]
      (d.scalarCoupledVarianceDifference hT.le W n k) ∧
    StronglyMeasurable[scalarNaturalPathFiltration d.T (d.scalarNormalizationGrid hT.le n k)]
      (d.scalarCoupledDiffusionDifference hT.le W n k) := by
  have h0 : StronglyMeasurable[scalarNaturalPathFiltration d.T ⟨0,⟨le_rfl,hT.le⟩⟩]
      (fun z : C(Icc (0:ℝ) d.T,ℝ) => z ⟨0,⟨le_rfl,hT.le⟩⟩) :=
    scalarPathPast_stronglyMeasurable _ _ (by fun_prop) (fun z w hw => hw _ le_rfl)
  have ha := d.scalarDrivenEulerVariance_stronglyMeasurable hT n (scalarNaturalPathFiltration d.T) _ h0 W hW k
  have hd := d.scalarDenormalizationStep_adapted (d.scalarNormalizationGrid hT.le n) k
  exact ⟨ha.sub (hd.pow 2),ha.measurable.sqrt.stronglyMeasurable.sub hd⟩

/-- Errors are measured against the coordinate at the same grid node.
The variance and square-root bounds keep their distinct elliptic factors. -/
theorem scalarCoupledDifferences_lipschitz (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ t h,0<h → LipschitzWith L (d.scalarEulerVariance t h))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ) (n k : ℕ) (hk : k<n+1)
    (z : C(Icc (0:ℝ) d.T,ℝ)) :
    (d.scalarCoupledVarianceDifference hT.le W n k z)^2≤(L:ℝ)^2*
      (d.scalarCoupledEuler hT.le W n (d.scalarNormalizationGrid hT.le n k) z-
        z (d.scalarNormalizationGrid hT.le n k))^2 ∧
    (d.scalarCoupledDiffusionDifference hT.le W n k z)^2≤(L:ℝ)^2/(4*d.amin)*
      (d.scalarCoupledEuler hT.le W n (d.scalarNormalizationGrid hT.le n k) z-
        z (d.scalarNormalizationGrid hT.le n k))^2 := by
  let ξ := fun z : C(Icc (0:ℝ) d.T,ℝ) => z ⟨0,⟨le_rfl,hT.le⟩⟩
  let τ := d.scalarNormalizationGrid hT.le n
  let x := d.scalarDrivenEulerState hT.le n ξ W k z
  let y := z (τ k)
  let a := d.scalarEulerVariance (τ k).1 (d.scalarEulerMesh n)
  have hdiff : |a x-a y|≤(L:ℝ)*|x-y| := by
    simpa only [Real.dist_eq] using (hL (τ k).1 (d.scalarEulerMesh n) (d.scalarEulerMesh_pos hT n)).dist_le_mul x y
  have hsq : (a x-a y)^2≤(L:ℝ)^2*(x-y)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    simpa only [sq_abs,mul_pow] using hh
  have hroot := elliptic_sqrt_difference_square (a x) (a y) d.amin d.amin_pos
    (d.scalarEulerVariance_bounds _ _ (d.scalarEulerMesh_pos hT n) x).1
    (d.scalarEulerVariance_bounds _ _ (d.scalarEulerMesh_pos hT n) y).1
  have he : d.scalarCoupledEuler hT.le W n (τ k) z=x :=
    d.scalarDrivenEulerProcess_grid hT n ξ W k hk.le z
  have hden : d.scalarDenormalizationStep τ k z=Real.sqrt (a y) := by
    simp only [scalarDenormalizationStep,scalarNormalizationStep,τ,
      d.scalarNormalizationGrid_cell hT n k hk,if_pos (d.scalarEulerMesh_pos hT n),inv_inv]
    rfl
  change _≤_*(d.scalarCoupledEuler hT.le W n (τ k) z-y)^2 ∧
    _≤_*(d.scalarCoupledEuler hT.le W n (τ k) z-y)^2
  rw [he]
  constructor
  · simpa only [scalarCoupledVarianceDifference,d.scalarFrozenVariance_eq_average hT n k hk,
      scalarDrivenEulerVariance] using hsq
  · change (Real.sqrt (a x)-d.scalarDenormalizationStep τ k z)^2≤(L:ℝ)^2/(4*d.amin)*(x-y)^2
    rw [hden]
    have hh := div_le_div_of_nonneg_right hsq (show 0≤4*d.amin from mul_nonneg (by norm_num) d.amin_pos.le)
    exact hroot.trans (by simpa only [div_mul_eq_mul_div] using hh)

/-- Exact decomposition before taking expectations; the common initial
value cancels, so individual initial second moments are not needed. -/
theorem scalarCoupledEuler_error_identity (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (n : ℕ) (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarCoupledEuler hT.le W n t z-z t=
      (d.scalarFrozenEulerProcess hT.le W n t z-z t)-
      elementaryMartingaleProcess (fun u (_ : C(Icc (0:ℝ) d.T,ℝ)) => u.1)
        (d.scalarNormalizationGrid hT.le n) (d.scalarCoupledVarianceDifference hT.le W n) (n+1) t z/2+
      elementaryMartingaleProcess W (d.scalarNormalizationGrid hT.le n)
        (d.scalarCoupledDiffusionDifference hT.le W n) (n+1) t z := by
  let ξ := fun z : C(Icc (0:ℝ) d.T,ℝ) => z ⟨0,⟨le_rfl,hT.le⟩⟩
  let τ := d.scalarNormalizationGrid hT.le n
  let clock := fun (u : Icc (0:ℝ) d.T) (_ : C(Icc (0:ℝ) d.T,ℝ)) => u.1
  have hD : elementaryMartingaleProcess clock τ (d.scalarDrivenEulerVariance hT.le n ξ W) (n+1) t z-
      elementaryMartingaleProcess clock τ (d.scalarFrozenVariance hT.le n) (n+1) t z=
      elementaryMartingaleProcess clock τ (d.scalarCoupledVarianceDifference hT.le W n) (n+1) t z :=
    elementaryMartingaleProcess_sub_coeff clock τ _ _ (n+1) t z
  have hS : elementaryMartingaleProcess W τ (d.scalarDrivenEulerDiffusion hT.le n ξ W) (n+1) t z-
      elementaryMartingaleProcess W τ (d.scalarDenormalizationStep τ) (n+1) t z=
      elementaryMartingaleProcess W τ (d.scalarCoupledDiffusionDifference hT.le W n) (n+1) t z :=
    elementaryMartingaleProcess_sub_coeff W τ _ _ (n+1) t z
  simp only [scalarCoupledEuler,scalarDrivenEulerProcess,scalarFrozenEulerProcess,
    d.scalarFrozenBracket_eq_clock hT n t z]
  dsimp only [ξ,τ,clock] at hD hS
  linarith

end OriginalLSVCoefficientValues
end
end LSV
