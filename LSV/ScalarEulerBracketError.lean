import LSV.ScalarPolygonalCell
import LSV.ScalarEulerQuadraticCompensator
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalar_cell_integrals_sum (f : ℝ → ℝ) (hf : Measurable f)
    (A : ℝ) (hb : ∀ s,|f s|≤A) (h : ℝ) (hh : 0<h) (n : ℕ) :
    (∑ k∈Finset.range n,∫ s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),f s)=
      ∫ s in Ioc 0 ((n:ℝ)*h),f s := by
  have hcell (k : ℕ) : (k:ℝ)*h≤((k+1:ℕ):ℝ)*h := by
    push_cast; nlinarith
  have hint (k : ℕ) : IntervalIntegrable f volume ((k:ℝ)*h) (((k+1:ℕ):ℝ)*h) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hcell k)).mpr
    apply Integrable.mono' (integrable_const A) hf.aestronglyMeasurable
    exact ae_of_all _ (fun s=>hb s)
  have he := intervalIntegral.sum_integral_adjacent_intervals (a:=fun k : ℕ=>(k:ℝ)*h)
    (n:=n) (fun k _=>hint k)
  simp_rw [intervalIntegral.integral_of_le (hcell _)] at he
  simp only [Nat.cast_zero,zero_mul] at he
  rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(n:ℝ)*h by positivity)] at he
  simpa using he

/-- Deterministic error between the cell-frozen compensator and the original
coefficient evaluated on the polygonal path. Time regularity is not used. -/
theorem scalarPolygonal_bracket_error (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (A : ℝ) (haB : ∀ sx,|a sx|≤A) (K : ℝ≥0)
    (hLip : ∀ᵐ s ∂volume,LipschitzWith K (fun x=>a (s,x)))
    (N n : ℕ) (hn : n≤N) (h : ℝ) (hh : 0<h) (z : ℕ → ℝ) :
    |(∫ s in Ioc 0 ((n:ℝ)*h),a (s,scalarPolygonal N h z s))-
      (∑ k∈Finset.range n,∫ s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),a (s,z k))|≤
      h*(K:ℝ)*(∑ k∈Finset.range n,|z (k+1)-z k|) := by
  have hp : Measurable (fun s=>a (s,scalarPolygonal N h z s)) :=
    ha.comp (measurable_id.prodMk
      (((scalarPolygonal_joint_continuous N h).comp
        (continuous_const.prodMk continuous_id)).measurable))
  rw [← scalar_cell_integrals_sum _ hp A (fun s=>haB _) h hh n,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc (∑ k∈Finset.range n,|_ - _|)
      ≤∑ k∈Finset.range n,h*(K:ℝ)*|z (k+1)-z k| := by
        apply Finset.sum_le_sum
        intro k hk
        exact scalarPolygonal_cell_coefficient_error a ha A haB K hLip N k
          ((Finset.mem_range.mp hk).trans_le hn) h hh z
    _ = _ := by rw [Finset.mul_sum]

namespace OriginalLSVCoefficientValues

theorem scalarEuler_grid_increment_fourth (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (k : ℕ)
    (hkT : ((k:ℝ)+1)*h≤d.T) :
    (∫⁻ z,ENNReal.ofReal ((z (k+1)-z k)^4)
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))≤
      ENNReal.ofReal (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*h^2) := by
  have hb := d.scalarEuler_polygonal_fourth_moment (k+1) h hh μ₀
    ((k:ℝ)*h) (((k:ℝ)+1)*h) (by positivity) (by nlinarith) (by simp) hkT
  have ht : ((k:ℝ)+1)*h=((k+1:ℕ):ℝ)*h := by simp
  rw [ht] at hb
  simp_rw [scalarPolygonal_grid (k+1) (k+1) le_rfl h hh.ne',
    scalarPolygonal_grid (k+1) k (Nat.le_succ _) h hh.ne'] at hb
  convert hb using 1
  congr 2
  push_cast
  ring

/-- A fourth-moment bound for the sum controlling the bracket error.
It decays as h^2 on a fixed time horizon, for the actual Euler law. -/
theorem scalarEuler_bracket_error_budget (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ)
    (hnT : (n:ℝ)*h≤d.T) :
    (∫⁻ z,ENNReal.ofReal ((h*(∑ k∈Finset.range n,|z (k+1)-z k|))^4)
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))≤
      ENNReal.ofReal (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*((n:ℝ)*h)^4*h^2) := by
  let C := 48*Real.exp (d.amax/2*(1+Real.sqrt d.T))
  have he (z : ℕ → ℝ) : (h*(∑ k∈Finset.range n,|z (k+1)-z k|))^4≤
      h^4*(n:ℝ)^3*(∑ k∈Finset.range n,(z (k+1)-z k)^4) := by
    have hb := pow_sum_le_card_mul_sum_pow
      (s:=Finset.range n) (f:=fun k=>|z (k+1)-z k|) (fun _ _=>abs_nonneg _) 3
    have hpow (x : ℝ) : |x|^4=x^4 := by
      calc |x|^4=(|x|^2)^2 := by ring
        _ = (x^2)^2 := by rw [sq_abs]
        _ = x^4 := by ring
    norm_num only [Finset.card_range,show 3+1=4 from rfl] at hb
    simp_rw [hpow] at hb
    rw [mul_pow]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by positivity : 0≤h^4)
  calc (∫⁻ z,ENNReal.ofReal ((h*(∑ k∈Finset.range n,|z (k+1)-z k|))^4)
        ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))
      ≤∫⁻ z,ENNReal.ofReal (h^4*(n:ℝ)^3*(∑ k∈Finset.range n,(z (k+1)-z k)^4))
        ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) :=
          lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (he z))
    _ = ENNReal.ofReal (h^4*(n:ℝ)^3)*
        ∑ k∈Finset.range n,(∫⁻ z,ENNReal.ofReal ((z (k+1)-z k)^4)
          ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0≤h^4*(n:ℝ)^3)]
      have hsum (z : ℕ → ℝ) : ENNReal.ofReal (∑ k∈Finset.range n,(z (k+1)-z k)^4)=
          ∑ k∈Finset.range n,ENNReal.ofReal ((z (k+1)-z k)^4) :=
        ENNReal.ofReal_sum_of_nonneg (fun k _=>by positivity)
      simp_rw [hsum]
      rw [lintegral_const_mul _ (by fun_prop),lintegral_finsetSum]
      intro k hk; fun_prop
    _ ≤ ENNReal.ofReal (h^4*(n:ℝ)^3)*∑ _k∈Finset.range n,ENNReal.ofReal (C*h^2) := by
      apply mul_le_mul' le_rfl (Finset.sum_le_sum _)
      intro k hk
      apply d.scalarEuler_grid_increment_fourth h hh μ₀ k
      apply le_trans _ hnT
      apply mul_le_mul_of_nonneg_right _ hh.le
      exact_mod_cast Finset.mem_range.mp hk
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : 0≤(n:ℝ)),
        ← ENNReal.ofReal_mul (by positivity : 0≤h^4*(n:ℝ)^3)]
      congr 1
      dsimp [C]
      ring

end OriginalLSVCoefficientValues
end
end LSV
