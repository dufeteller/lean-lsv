import LSV.LocalizedPartitionFourthVanishing
import LSV.UniformIntervalSubdivision
import LSV.MartingaleGaussianCharacteristic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Continuity, boundedness and a unit-speed compensator upper bound make
the accumulated fourth moments of deterministic partition increments vanish.
In particular no fourth-moment rate is supplied as an assumption. -/
theorem bounded_continuous_martingale_fourth_partitions
    {Ω:Type*} [MeasurableSpace Ω] (T:ℝ) (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) T) (inferInstance:MeasurableSpace Ω))
    (M A:Icc (0:ℝ) T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hQ:Martingale (fun t ω=>(M t ω)^2-A t ω) ℱ μ)
    (hA:∀s t:Icc (0:ℝ) T,s≤t→∀ᵐω∂μ,A t ω-A s ω≤t.1-s.1)
    (hc:∀ᵐω∂μ,Continuous (M · ω)) (R:ℝ) (hR:0≤R)
    (hb:∀ᵐω∂μ,∀t,|M t ω|≤R)
    (s t:Icc (0:ℝ) T) (hst:s≤t) :
    Tendsto (fun n=>∑k∈Finset.range (n+1),∫ω,
      (M (uniformIntervalSubdivision s t hst n (k+1)) ω-
       M (uniformIntervalSubdivision s t hst n k) ω)^4 ∂μ) atTop (𝓝 0) := by
  let τ:=uniformIntervalSubdivision s t hst
  let X:=fun n k ω=>M (τ n (k+1)) ω-M (τ n k) ω
  let δ:=fun n k=>(τ n (k+1)).1-(τ n k).1
  let ε:=fun n ω=>‖fun k:Fin (n+1)=>X n k ω‖
  have hτ (n):Monotone (τ n):=uniformIntervalSubdivision_monotone s t hst n
  have hM2 (u):MemLp (M u) 2 μ:=MemLp.of_bound
    ((hM.stronglyMeasurable u).mono (ℱ.le _)).aestronglyMeasurable R
      (hb.mono (fun ω hω=>by rw [Real.norm_eq_abs];exact hω u))
  have hXm (n k):Measurable (X n k):=
    ((hM.stronglyMeasurable _).mono (ℱ.le _)).measurable.sub
      ((hM.stronglyMeasurable _).mono (ℱ.le _)).measurable
  have hXb:∀ᵐω∂μ,∀n k,|X n k ω|≤2*R := hb.mono (fun ω hω n k=>
    (abs_sub _ _).trans (by linarith [hω (τ n (k+1)),hω (τ n k)]))
  have hX2 (n k):MemLp (fun ω=>(X n k ω)^2) 2 μ:=MemLp.of_bound
    ((hXm n k).pow_const 2).aestronglyMeasurable ((2*R)^2) (hXb.mono (fun ω hω=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hω n k) 2))
  have hεm (n):Measurable (ε n):=(measurable_pi_lambda (fun k:Fin (n+1)=>hXm n k)).norm
  have hεb (n):∀ᵐω∂μ,|ε n ω|≤2*R := hXb.mono (fun ω hω=>by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun k=>by
      rw [Real.norm_eq_abs];exact hω n k))
  have hεlim:∀ᵐω∂μ,Tendsto (fun n=>ε n ω) atTop (𝓝 0) := by
    filter_upwards [hc] with ω hω
    have hu:=CompactSpace.uniformContinuous_of_continuous hω
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨a,ha,hua⟩:=Metric.uniformContinuous_iff.mp hu e he
    have hh:=uniform_mesh_tendsto_zero (t.1-s.1)
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hh a ha
    refine ⟨N,fun n hn=>?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    apply (pi_norm_lt_iff he).mpr
    intro k
    have hcell:=uniformIntervalSubdivision_cell s t hst n k k.2
    have hdist:dist (τ n (k+1)) (τ n k)<a := by
      change |(τ n (k+1)).1-(τ n k).1|<a
      rw [hcell]
      simpa only [Real.dist_eq,sub_zero] using hN n hn
    simpa only [X,Real.norm_eq_abs,Real.dist_eq] using hua hdist
  have hd (n):(∑k∈Finset.range (n+1),δ n k)≤t.1-s.1 := by
    rw [show (∑k∈Finset.range (n+1),δ n k)=
      (τ n (n+1)).1-(τ n 0).1 from Finset.sum_range_sub (fun k=>(τ n k).1) (n+1)]
    simp only [τ,uniformIntervalSubdivision_end,uniformIntervalSubdivision_zero,le_refl]
  exact conditional_variance_partition_fourth_vanishes μ ℱ τ hτ X (fun n=>n+1) δ
    (fun n k=>sub_nonneg.mpr (hτ n (Nat.le_succ _))) (t.1-s.1) (2*R)
    (sub_nonneg.mpr hst) (by positivity) hd hX2
    (fun n k=>(hM.stronglyMeasurable _).sub
      ((hM.stronglyMeasurable _).mono (ℱ.mono (hτ n (Nat.le_succ k)))))
    (fun n k=>martingale_increment_conditional_variance_le μ ℱ M A hM hQ hM2
      (τ n k) (τ n (k+1)) (hτ n (Nat.le_succ _)) _ (hA _ _ (hτ n (Nat.le_succ _))))
    ε (fun n=>(hεm n).aestronglyMeasurable) hεb hεlim
    (fun n=>ae_of_all _ (fun ω k hk=>by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact norm_le_pi_norm (fun k:Fin (n+1)=>X n k ω) ⟨k,hk⟩))

end
end LSV
