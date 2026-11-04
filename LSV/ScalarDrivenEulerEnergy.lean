import LSV.ScalarDrivenEulerDifference

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Mean-square error at an arbitrary deterministic time. -/
def scalarCoupledEulerEnergy (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (n : ℕ) (t : Icc (0:ℝ) d.T) : ℝ :=
  ∫ z,(d.scalarCoupledEuler hT W n t z-z t)^2 ∂(P:Measure _)

/-- Concrete recursive Euler error estimates. At a grid point j the right
side contains only k<j; at general times it uses all grid errors. The only
consistency budget is that proved for the SAME weak solution. -/
theorem scalarCoupledEuler_energy_budget (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ t h,0<h → LipschitzWith L (d.scalarEulerVariance t h))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W)
    (n : ℕ) (r : ℝ)
    (hR : ∀ t,MemLp (fun z => d.scalarFrozenEulerProcess hT.le W n t z-z t) 2 (P:Measure _) ∧
      (∫ z,(d.scalarFrozenEulerProcess hT.le W n t z-z t)^2 ∂(P:Measure _))≤r) :
    (∀ t,MemLp (fun z => d.scalarCoupledEuler hT.le W n t z-z t) 2 (P:Measure _)) ∧
    (∀ j≤n+1,d.scalarCoupledEulerEnergy hT.le P W n (d.scalarNormalizationGrid hT.le n j)≤
      3*r+(3*d.T*(L:ℝ)^2/4+3*(L:ℝ)^2/(4*d.amin))*d.scalarEulerMesh n*
        ∑ k∈Finset.range j,d.scalarCoupledEulerEnergy hT.le P W n (d.scalarNormalizationGrid hT.le n k)) ∧
    (∀ t,d.scalarCoupledEulerEnergy hT.le P W n t≤
      3*r+(3*d.T*(L:ℝ)^2/4+3*(L:ℝ)^2/(4*d.amin))*d.scalarEulerMesh n*
        ∑ k∈Finset.range (n+1),d.scalarCoupledEulerEnergy hT.le P W n (d.scalarNormalizationGrid hT.le n k)) := by
  let μ : Measure C(Icc (0:ℝ) d.T,ℝ) := P
  let ℱ := scalarNaturalPathFiltration d.T
  let τ := d.scalarNormalizationGrid hT.le n
  let D := d.scalarCoupledVarianceDifference hT.le W n
  let S := d.scalarCoupledDiffusionDifference hT.le W n
  let B := elementaryMartingaleProcess (fun t (_ : C(Icc (0:ℝ) d.T,ℝ)) => t.1) τ D (n+1)
  let I := elementaryMartingaleProcess W τ S (n+1)
  let E := fun k => d.scalarCoupledEulerEnergy hT.le P W n (τ k)
  have ha : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  have hDa (k) : StronglyMeasurable[ℱ (τ k)] (D k) :=
    (d.scalarCoupledDifferences_adapted hT W hW.stronglyAdapted n k).1
  have hSa (k) : StronglyMeasurable[ℱ (τ k)] (S k) :=
    (d.scalarCoupledDifferences_adapted hT W hW.stronglyAdapted n k).2
  have hDb (k z) : |D k z|≤2*d.amax := (d.scalarCoupledDifferences_bounds hT W n k z).1
  have hSb (k z) : |S k z|≤2*Real.sqrt d.amax := (d.scalarCoupledDifferences_bounds hT W n k z).2
  have hD2 (k) : MemLp (D k) 2 μ := (memLp_const (2*d.amax)).mono'
    ((hDa k).mono (ℱ.le _)).aestronglyMeasurable (ae_of_all _ (hDb k))
  have hS2 (k) : MemLp (S k) 2 μ := (memLp_const (2*Real.sqrt d.amax)).mono'
    ((hSa k).mono (ℱ.le _)).aestronglyMeasurable (ae_of_all _ (hSb k))
  have hB2 (t) : MemLp (B t) 2 μ := elementaryMartingaleProcess_memLp_two μ _ (fun _ => memLp_const _)
    τ D (n+1) (fun k _ => (hD2 k).aestronglyMeasurable) (2*d.amax) (fun k _ => hDb k) t
  have hI2 (t) : MemLp (I t) 2 μ := elementaryMartingaleProcess_memLp_two μ W hW.memLp_two
    τ S (n+1) (fun k _ => (hS2 k).aestronglyMeasurable) (2*Real.sqrt d.amax) (fun k _ => hSb k) t
  have hmem (t) : MemLp (fun z => d.scalarCoupledEuler hT.le W n t z-z t) 2 μ := by
    have hh := ((hR t).1.sub ((hB2 t).mul_const (2:ℝ)⁻¹)).add (hI2 t)
    change MemLp (fun z => (d.scalarFrozenEulerProcess hT.le W n t z-z t)-B t z*2⁻¹+I t z) 2 μ at hh
    simpa only [d.scalarCoupledEuler_error_identity hT W n t,div_eq_mul_inv] using hh
  have hraw (t) : d.scalarCoupledEulerEnergy hT.le P W n t≤
      3*r+(3/4:ℝ)*(∫ z,(B t z)^2 ∂μ)+3*(∫ z,(I t z)^2 ∂μ) := by
    have hE : Integrable (fun z => (d.scalarCoupledEuler hT.le W n t z-z t)^2) μ := (hmem t).integrable_sq
    have hRR : Integrable (fun z => (d.scalarFrozenEulerProcess hT.le W n t z-z t)^2) μ := (hR t).1.integrable_sq
    have hbound : (∫ z,(d.scalarCoupledEuler hT.le W n t z-z t)^2 ∂μ)≤
        3*(∫ z,(d.scalarFrozenEulerProcess hT.le W n t z-z t)^2 ∂μ)+
          (3/4:ℝ)*(∫ z,(B t z)^2 ∂μ)+3*(∫ z,(I t z)^2 ∂μ) := by
      have hRD : Integrable (fun z => 3*(d.scalarFrozenEulerProcess hT.le W n t z-z t)^2+(3/4:ℝ)*(B t z)^2) μ :=
        (hRR.const_mul 3).add ((hB2 t).integrable_sq.const_mul (3/4:ℝ))
      rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
        ← integral_add (hRR.const_mul 3) ((hB2 t).integrable_sq.const_mul (3/4:ℝ)),
        ← integral_add hRD ((hI2 t).integrable_sq.const_mul 3)]
      apply integral_mono hE
        (((hRR.const_mul 3).add ((hB2 t).integrable_sq.const_mul (3/4:ℝ))).add ((hI2 t).integrable_sq.const_mul 3))
      intro z
      change (d.scalarCoupledEuler hT.le W n t z-z t)^2≤
        3*(d.scalarFrozenEulerProcess hT.le W n t z-z t)^2+(3/4:ℝ)*(B t z)^2+3*(I t z)^2
      rw [d.scalarCoupledEuler_error_identity hT W n t z]
      change ((d.scalarFrozenEulerProcess hT.le W n t z-z t)-B t z/2+I t z)^2≤
        3*(d.scalarFrozenEulerProcess hT.le W n t z-z t)^2+(3/4:ℝ)*(B t z)^2+3*(I t z)^2
      nlinarith [sq_nonneg ((d.scalarFrozenEulerProcess hT.le W n t z-z t)+B t z/2),
        sq_nonneg ((d.scalarFrozenEulerProcess hT.le W n t z-z t)-I t z),sq_nonneg (B t z/2+I t z)]
    have hh := (hR t).2
    change (∫ z,(d.scalarFrozenEulerProcess hT.le W n t z-z t)^2 ∂μ)≤r at hh
    exact hbound.trans (by linarith)
  have hDE (k) (hk : k<n+1) : (∫ z,(D k z)^2 ∂μ)≤(L:ℝ)^2*E k := by
    dsimp only [E,scalarCoupledEulerEnergy]
    rw [← integral_const_mul]
    exact integral_mono (hD2 k).integrable_sq ((hmem (τ k)).integrable_sq.const_mul _)
      (fun z => (d.scalarCoupledDifferences_lipschitz hT L hL W n k hk z).1)
  have hSE (k) (hk : k<n+1) : (∫ z,(S k z)^2 ∂μ)≤(L:ℝ)^2/(4*d.amin)*E k := by
    dsimp only [E,scalarCoupledEulerEnergy]
    rw [← integral_const_mul]
    exact integral_mono (hS2 k).integrable_sq ((hmem (τ k)).integrable_sq.const_mul _)
      (fun z => (d.scalarCoupledDifferences_lipschitz hT L hL W n k hk z).2)
  have hsumD (j) (hj : j≤n+1) : (∑ k∈Finset.range j,∫ z,(D k z)^2 ∂μ)≤(L:ℝ)^2*∑ k∈Finset.range j,E k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => hDE k ((Finset.mem_range.mp hk).trans_le hj))
  have hsumS (j) (hj : j≤n+1) : (∑ k∈Finset.range j,∫ z,(S k z)^2 ∂μ)≤(L:ℝ)^2/(4*d.amin)*∑ k∈Finset.range j,E k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => hSE k ((Finset.mem_range.mp hk).trans_le hj))
  have hfinish (t) (j) (hj : j≤n+1)
      (hBe : (∫ z,(B t z)^2 ∂μ)≤d.T*d.scalarEulerMesh n*∑ k∈Finset.range j,∫ z,(D k z)^2 ∂μ)
      (hIe : (∫ z,(I t z)^2 ∂μ)≤d.scalarEulerMesh n*∑ k∈Finset.range j,∫ z,(S k z)^2 ∂μ) :
      d.scalarCoupledEulerEnergy hT.le P W n t≤
        3*r+(3*d.T*(L:ℝ)^2/4+3*(L:ℝ)^2/(4*d.amin))*d.scalarEulerMesh n*∑ k∈Finset.range j,E k := by
    have hb' := hBe.trans (mul_le_mul_of_nonneg_left (hsumD j hj)
      (mul_nonneg hT.le (d.scalarEulerMesh_pos hT n).le))
    have hi' := hIe.trans (mul_le_mul_of_nonneg_left (hsumS j hj) (d.scalarEulerMesh_pos hT n).le)
    calc
      _≤3*r+(3/4:ℝ)*(∫ z,(B t z)^2 ∂μ)+3*(∫ z,(I t z)^2 ∂μ) := hraw t
      _≤3*r+(3/4:ℝ)*(d.T*d.scalarEulerMesh n*((L:ℝ)^2*∑ k∈Finset.range j,E k))+
          3*(d.scalarEulerMesh n*((L:ℝ)^2/(4*d.amin)*∑ k∈Finset.range j,E k)) := by linarith
      _=_ := by ring
  refine ⟨hmem,?_,?_⟩
  · intro j hj
    refine hfinish (τ j) j hj ?_ ?_
    · exact d.uniformStepProcess_clock_grid_energy_le hT μ n D
        (fun k => (hD2 k).aestronglyMeasurable) (2*d.amax) hDb j hj
    · exact (d.uniformStepProcess_grid_energy hT μ ℱ W hW.martingale hW.square_martingale hW.memLp_two
        n S hSa (2*Real.sqrt d.amax) (by positivity) hSb j hj).le
  · intro t
    refine hfinish t (n+1) le_rfl ?_ ?_
    · exact d.uniformStepProcess_clock_all_time_energy_le hT μ n D
        (fun k => (hD2 k).aestronglyMeasurable) (2*d.amax) (by positivity) hDb t
    · exact d.uniformStepProcess_all_time_energy_le hT μ ℱ W hW.martingale hW.square_martingale hW.memLp_two
        n S hSa (2*Real.sqrt d.amax) (by positivity) hSb t

end OriginalLSVCoefficientValues
end
end LSV
