import LSV.QuadraticPartitionOrthogonality
import LSV.ScalarQuadraticResidualMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Mean-square error for quadratic sums of the limiting martingale.
The right side tends to zero on refining deterministic partitions. -/
theorem scalarPath_quadratic_partition_error (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hA : ∀ t,Continuous (d.scalarPathBracket hT t))
    (hM : Martingale (d.scalarPathCompensated hT) (scalarNaturalPathFiltration d.T)
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (hQ : Martingale (d.scalarPathSquareCompensated hT) (scalarNaturalPathFiltration d.T)
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (C : ℝ) (hC : 0≤C)
    (hinc : ∀ s t : Icc (0:ℝ) d.T,
      (∫⁻ z,ENNReal.ofReal ((z t-z s)^4) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2))
    (τ : ℕ → Icc (0:ℝ) d.T) (hτ : Monotone τ) (N : ℕ) :
    (∫ z,((∑ k∈Finset.range N,(d.scalarPathCompensated hT (τ (k+1)) z-
          d.scalarPathCompensated hT (τ k) z)^2)-
        (d.scalarPathBracket hT (τ N) z-d.scalarPathBracket hT (τ 0) z))^2
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
      (16*(C+(d.amax/2)^4*d.T^2)+2*d.amax^2)*
        ∑ k∈Finset.range N,((τ (k+1)).1-(τ k).1)^2 := by
  let μ := (P:Measure C(Icc (0:ℝ) d.T,ℝ))
  let ℱ := scalarNaturalPathFiltration d.T
  let X := fun k=>d.scalarQuadraticResidual hT (τ k) (τ (k+1))
  have hM2 (t : Icc (0:ℝ) d.T) : MemLp (d.scalarPathCompensated hT t) 2 μ := by
    have hx := hinc ⟨0,⟨le_rfl,hT⟩⟩ t
    simp only [sub_zero] at hx
    have h4 := d.scalarPathCompensated_fourth_bound hT P t (hA t) (C*t.1^2) (by positivity) hx
    have hm : Measurable (d.scalarPathCompensated hT t) := by
      unfold scalarPathCompensated
      exact (by fun_prop : Measurable (fun z:C(Icc (0:ℝ) d.T,ℝ)=>z t-z ⟨0,⟨le_rfl,hT⟩⟩)).add
        ((hA t).measurable.div_const 2)
    exact (fourth_error_lower_moments μ _ hm _ (by positivity) h4).1
  have hmom (k : ℕ) := d.scalarQuadraticResidual_moments hT P hA C hC hinc (τ k) (τ (k+1)) (hτ (Nat.le_succ k))
  have ha (k : ℕ) : StronglyMeasurable[ℱ (τ (k+1))] (X k) := by
    have hs := (hM.stronglyMeasurable (τ k)).mono (ℱ.mono (hτ (Nat.le_succ k)))
    have hAs := (scalarPathPast_stronglyMeasurable (τ k) _ (hA (τ k)) (d.scalarPathBracket_past hT (τ k))).mono
      (ℱ.mono (hτ (Nat.le_succ k)))
    have hAt := scalarPathPast_stronglyMeasurable (τ (k+1)) _ (hA (τ (k+1))) (d.scalarPathBracket_past hT (τ (k+1)))
    exact (((hM.stronglyMeasurable (τ (k+1))).sub hs).pow 2).sub (hAt.sub hAs)
  have hz (k : ℕ) : condExp (ℱ (τ k)) μ (X k)=ᵐ[μ] (fun _=>0) :=
    martingale_quadratic_increment_condExp_zero μ ℱ _ _ hM hQ hM2 (τ k) (τ (k+1)) (hτ (Nat.le_succ k))
  have ho := conditional_zero_partition_orthogonal μ ℱ τ hτ X N (fun k _=>(hmom k).1)
    (fun k _=>ha k) (fun k _=>hz k)
  have he := integral_sq_sum_of_orthogonal μ X N (fun k _=>(hmom k).1) ho
  have hsum (z : C(Icc (0:ℝ) d.T,ℝ)) :
      (∑ k∈Finset.range N,X k z)=
      (∑ k∈Finset.range N,(d.scalarPathCompensated hT (τ (k+1)) z-d.scalarPathCompensated hT (τ k) z)^2)-
        (d.scalarPathBracket hT (τ N) z-d.scalarPathBracket hT (τ 0) z) := by
    change (∑ k∈Finset.range N,((d.scalarPathCompensated hT (τ (k+1)) z-d.scalarPathCompensated hT (τ k) z)^2-
      (d.scalarPathBracket hT (τ (k+1)) z-d.scalarPathBracket hT (τ k) z)))=_
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun k=>d.scalarPathBracket hT (τ k) z)]
  simp_rw [hsum] at he
  rw [he,Finset.mul_sum]
  exact Finset.sum_le_sum (fun k _=>(hmom k).2)

/-- Quadratic sums converge in mean square to the increment of the original
integrated variance on every deterministic partition family with vanishing
mesh. The mesh conditions concern partitions only, not the model hypotheses. -/
theorem scalarPath_quadratic_variation_tendsto (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hA : ∀ t,Continuous (d.scalarPathBracket hT t))
    (hM : Martingale (d.scalarPathCompensated hT) (scalarNaturalPathFiltration d.T)
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (hQ : Martingale (d.scalarPathSquareCompensated hT) (scalarNaturalPathFiltration d.T)
      (P:Measure C(Icc (0:ℝ) d.T,ℝ)))
    (C : ℝ) (hC : 0≤C)
    (hinc : ∀ s t : Icc (0:ℝ) d.T,
      (∫⁻ z,ENNReal.ofReal ((z t-z s)^4) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2))
    (τ : ℕ → ℕ → Icc (0:ℝ) d.T) (hτ : ∀ n,Monotone (τ n)) (N : ℕ → ℕ)
    (mesh : ℕ → ℝ) (hmesh : ∀ n,0≤mesh n) (hmesh0 : Tendsto mesh atTop (𝓝 0))
    (hstep : ∀ n,∀ k<N n,(τ n (k+1)).1-(τ n k).1≤mesh n) :
    Tendsto (fun n=>∫ z,((∑ k∈Finset.range (N n),(d.scalarPathCompensated hT (τ n (k+1)) z-
          d.scalarPathCompensated hT (τ n k) z)^2)-
        (d.scalarPathBracket hT (τ n (N n)) z-d.scalarPathBracket hT (τ n 0) z))^2
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop (𝓝 0) := by
  let B := 16*(C+(d.amax/2)^4*d.T^2)+2*d.amax^2
  have hB : 0≤B := by dsimp [B]; positivity
  have hs (n : ℕ) : (∑ k∈Finset.range (N n),((τ n (k+1)).1-(τ n k).1)^2)≤mesh n*d.T := by
    calc (∑ k∈Finset.range (N n),((τ n (k+1)).1-(τ n k).1)^2)
        ≤∑ k∈Finset.range (N n),mesh n*((τ n (k+1)).1-(τ n k).1) := by
          apply Finset.sum_le_sum
          intro k hk
          have hp : 0≤(τ n (k+1)).1-(τ n k).1 := sub_nonneg.mpr (hτ n (Nat.le_succ k))
          nlinarith [mul_le_mul_of_nonneg_right (hstep n k (Finset.mem_range.mp hk)) hp]
      _ = mesh n*((τ n (N n)).1-(τ n 0).1) := by rw [← Finset.mul_sum,Finset.sum_range_sub (fun k=>(τ n k).1)]
      _ ≤mesh n*d.T := mul_le_mul_of_nonneg_left (by linarith [(τ n (N n)).2.2,(τ n 0).2.1]) (hmesh n)
  apply squeeze_zero (fun n=>integral_nonneg (fun z=>sq_nonneg _)) (fun n=>?_)
    (show Tendsto (fun n=>B*(mesh n*d.T)) atTop (𝓝 0) from by
      simpa using (hmesh0.mul_const d.T).const_mul B)
  exact (d.scalarPath_quadratic_partition_error hT P hA hM hQ C hC hinc (τ n) (hτ n) (N n)).trans
    (mul_le_mul_of_nonneg_left (hs n) hB)

end OriginalLSVCoefficientValues
end
end LSV
