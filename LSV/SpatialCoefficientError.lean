import LSV.LocalCoefficientStrongConvergence
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A common spatial Lipschitz bound upgrades almost-everywhere convergence
to convergence at every spatial point, for the continuous representative.
This is used only in space; there is no time continuity assumption. -/
theorem lipschitz_ae_tendsto_everywhere (fn : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (K : ℝ≥0) (hfn : ∀ n, LipschitzWith K (fn n)) (hf : Continuous f)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) :
    (∀ x, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) ∧ LipschitzWith K f := by
  have heq : Equicontinuous fn := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro e he
    refine ⟨e/(K+1),div_pos he (by positivity),?_⟩
    intro y hy n
    have hKy : (K:ℝ)*dist y x < e := by
      have h := (lt_div_iff₀ (by positivity : (0:ℝ)<K+1)).mp hy
      nlinarith [show 0 ≤ dist y x from dist_nonneg]
    exact ((hfn n).dist_le_mul x y).trans_lt (by simpa only [dist_comm] using hKy)
  have hall (x : ℝ) : Tendsto (fun n => fn n x) atTop (𝓝 (f x)) := by
    apply (heq x).tendsto_of_mem_closure hf.continuousAt.continuousWithinAt
      (s:={x | Tendsto (fun n => fn n x) atTop (𝓝 (f x))})
      (fun _ h => h)
    exact (Measure.dense_of_ae hae) x
  refine ⟨hall,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  exact le_of_tendsto ((hall x).dist (hall y))
    (Eventually.of_forall (fun n => (hfn n).dist_le_mul x y))

/-- Quantitative local L1-to-pointwise estimate for a bounded Lipschitz
function. The enlarged interval avoids any boundary extension assumption.
The constant is independent of the point and of the interval radius. -/
theorem lipschitz_local_error_square (f : ℝ → ℝ) (K : ℝ≥0)
    (hf : LipschitzWith K f) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B)
    (L x : ℝ) (hx : |x| ≤ L) :
    |f x|^2 ≤ (2*(K:ℝ)+2*B+2)*(∫ y in Icc (-L-1) (L+1), |f y|) := by
  let A := |f x|
  let C := 2*(K:ℝ)+2*B+2
  let r := A/C
  have hA : 0 ≤ A := abs_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  have hr : 0 ≤ r := div_nonneg hA hC.le
  have hr1 : r ≤ 1 := by
    apply (div_le_one hC).mpr
    have haB : A ≤ B := hb x
    dsimp [C]
    linarith [K.coe_nonneg]
  have hKr : (K:ℝ)*r ≤ A/2 := by
    dsimp [r]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hC).mpr
    dsimp [C]
    nlinarith [mul_nonneg hA hB]
  have hlo : ∀ y ∈ Icc (x-r) (x+r), A/2 ≤ |f y| := by
    intro y hy
    have hyd : |x-y| ≤ r := abs_le.mpr (by constructor <;> linarith [hy.1,hy.2])
    have hd : |f x-f y| ≤ (K:ℝ)*r := by
      have h := hf.dist_le_mul x y
      rw [Real.dist_eq,Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left hyd K.coe_nonneg)
    have ht : |f x| ≤ |f x-f y|+|f y| := by
      simpa only [sub_add_cancel] using (abs_add_le (f x-f y) (f y))
    dsimp [A] at *
    linarith
  have hint : IntegrableOn (fun y => |f y|) (Icc (-L-1) (L+1)) volume :=
    hf.continuous.abs.locallyIntegrable.integrableOn_isCompact
    (isCompact_Icc : IsCompact (Icc (-L-1) (L+1)))
  have hsub : Icc (x-r) (x+r) ⊆ Icc (-L-1) (L+1) := by
    intro y hy
    have hxx := abs_le.mp hx
    constructor <;> linarith [hy.1,hy.2,hxx.1,hxx.2]
  have hlower := setIntegral_ge_of_const_le_real measurableSet_Icc
    (isCompact_Icc.measure_lt_top.ne : volume (Icc (x-r) (x+r)) ≠ ⊤)
    hlo (hint.mono_set hsub)
  rw [Real.volume_real_Icc_of_le (by linarith : x-r ≤ x+r)] at hlower
  have hu := setIntegral_mono_set hint
    (ae_of_all _ (fun y => abs_nonneg (f y))) (ae_of_all _ (fun _ h => hsub h))
  have hm : A*r ≤ ∫ y in Icc (-L-1) (L+1), |f y| := by nlinarith
  have hm' := mul_le_mul_of_nonneg_right hm hC.le
  have he : A*r*C=A^2 := by dsimp [r]; field_simp
  rw [he] at hm'
  simpa only [A,C,mul_comm] using hm'

end
end LSV
