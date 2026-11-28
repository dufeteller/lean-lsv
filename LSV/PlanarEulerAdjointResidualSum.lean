import LSV.PlanarContinuousPathLimit

open Filter
open scoped Topology BigOperators
set_option autoImplicit false
namespace LSV

/-- Accumulating a local error of orders h^(3/2) and h² over a partition
of length T gives a total error of orders sqrt(h) and h. -/
theorem planarEuler_sum_local_residual_le (T : ℝ) (hT : 0<T)
    (r : ℕ → ℕ → ℝ) (A B : ℝ)
    (hstep : ∀j k, k≤j →
      r j k ≤ A*(Real.sqrt (planarEulerMesh T j))^3+B*(planarEulerMesh T j)^2)
    (j : ℕ) :
    (∑k∈Finset.range (j+1), r j k) ≤
      T*(A*Real.sqrt (planarEulerMesh T j)+B*planarEulerMesh T j) := by
  let h := planarEulerMesh T j
  have hh : 0<h := planarEulerMesh_pos T hT j
  have hsq : (Real.sqrt h)^2=h := Real.sq_sqrt hh.le
  have hcube : (Real.sqrt h)^3=h*Real.sqrt h := by rw [pow_succ,hsq]
  have hcover : ((j+1:ℕ):ℝ)*h=T := planarEulerMesh_covers T j
  calc
    _ ≤ ∑_k∈Finset.range (j+1), (A*(Real.sqrt h)^3+B*h^2) :=
      Finset.sum_le_sum (fun k hk => hstep j k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ = (((j+1:ℕ):ℝ)*h)*(A*Real.sqrt h+B*h) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hcube]
      ring
    _ = _ := by rw [hcover]

theorem planarEuler_sum_local_residual_tendsto (T : ℝ) (hT : 0<T)
    (r : ℕ → ℕ → ℝ) (A B : ℝ)
    (hnonneg : ∀j k, k≤j → 0≤r j k)
    (hstep : ∀j k, k≤j →
      r j k ≤ A*(Real.sqrt (planarEulerMesh T j))^3+B*(planarEulerMesh T j)^2) :
    Tendsto (fun j => ∑k∈Finset.range (j+1), r j k) atTop (𝓝 0) := by
  have hm := planarEulerMesh_tendsto_zero T
  have hs : Tendsto (fun j => Real.sqrt (planarEulerMesh T j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hm
  have hu : Tendsto (fun j => T*(A*Real.sqrt (planarEulerMesh T j)+B*planarEulerMesh T j))
      atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((hs.const_mul A).add (hm.const_mul B)).const_mul T
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j => Finset.sum_nonneg (fun k hk => hnonneg j k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
    (planarEuler_sum_local_residual_le T hT r A B hstep)

end LSV
