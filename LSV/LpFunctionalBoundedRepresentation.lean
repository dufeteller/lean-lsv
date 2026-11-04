import LSV.LpFunctionalSignedMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

private theorem simpleFunction_multiplier_integrable (D : Ω → ℝ) (hD : Integrable D μ)
    (f : SimpleFunc Ω ℝ) : Integrable (fun z=>D z*f z) μ := by
  obtain ⟨C,hC⟩ := f.finite_range.isBounded.exists_norm_le
  exact hD.mul_bdd f.aestronglyMeasurable (ae_of_all _ (fun z=>hC _ (mem_range_self z)))

/-- An integrable density representing indicators also represents simple
functions. The density here can be the Radon--Nikodym derivative constructed
from the functional; it is not supplied by a weak compactness assumption. -/
theorem lpFunctional_simple_representation
    (Λ : Lp ℝ q μ →L[ℝ] ℝ) (D : Ω → ℝ) (hD : Integrable D μ)
    (hset : ∀ (s : Set Ω) (hs : MeasurableSet s), (∫ z in s,D z ∂μ)=
      Λ (indicatorConstLp q hs (measure_ne_top μ s) (1:ℝ)))
    (f : SimpleFunc Ω ℝ) (hf : MemLp f q μ) :
    Λ (hf.toLp f) = ∫ z,D z*f z ∂μ := by
  have hmem (f : SimpleFunc Ω ℝ) : MemLp f q μ :=
    SimpleFunc.memLp_of_finite_measure_preimage q (fun _ _=>measure_lt_top μ _)
  induction f using SimpleFunc.induction with
  | @const c s hs =>
    have hfun : (SimpleFunc.piecewise s hs (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0) : Ω→ℝ)=
        s.indicator (fun _=>c) := by ext z; simp [SimpleFunc.piecewise_apply]; split_ifs <;> simp_all
    have hLp : hf.toLp _ = c • indicatorConstLp q hs (measure_ne_top μ s) (1:ℝ) := by
      apply Lp.ext
      filter_upwards [hf.coeFn_toLp,Lp.coeFn_smul c (indicatorConstLp q hs (measure_ne_top μ s) (1:ℝ)),
        indicatorConstLp_coeFn (p:=q) (hs:=hs) (hμs:=measure_ne_top μ s) (c:=(1:ℝ))] with z h1 h2 h3
      rw [h1,h2]
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [h3]
      change (SimpleFunc.piecewise s hs (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0) : Ω→ℝ) z=_
      rw [hfun]
      by_cases hz:z∈s <;> simp [hz]
    rw [hLp,map_smul,←hset s hs,smul_eq_mul]
    rw [hfun]
    have he : (fun z=>D z*s.indicator (fun _=>c) z)=s.indicator (fun z=>c*D z) := by
      ext z; by_cases hz:z∈s <;> simp [hz,mul_comm]
    rw [he,integral_indicator hs,integral_const_mul]
  | @add f g hd hf0 hg0 =>
    have he : hf.toLp (f+g)=(hmem f).toLp f+(hmem g).toLp g := by
      exact MemLp.toLp_add (hmem f) (hmem g)
    rw [he,map_add,hf0 (hmem f),hg0 (hmem g)]
    simp only [SimpleFunc.add_apply,mul_add]
    exact (integral_add (simpleFunction_multiplier_integrable μ D hD f)
      (simpleFunction_multiplier_integrable μ D hD g)).symm

/-- Representation on every bounded measurable function, proved by simple
approximation in Lq and dominated convergence against the L1 density. This
step does not presuppose any Lr bound on that density. -/
theorem lpFunctional_bounded_representation
    (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ) (D : Ω → ℝ) (hD : Integrable D μ)
    (hset : ∀ (s : Set Ω) (hs : MeasurableSet s), (∫ z in s,D z ∂μ)=
      Λ (indicatorConstLp q hs (measure_ne_top μ s) (1:ℝ)))
    (f : Ω → ℝ) (hfm : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z, |f z| ≤ C) (hf : MemLp f q μ) :
    Λ (hf.toLp f) = ∫ z,D z*f z ∂μ := by
  let fn := SimpleFunc.approxOn f hfm (range f ∪ {0}) 0 (by simp)
  have hn (n : ℕ) : MemLp (fn n) q μ := SimpleFunc.memLp_approxOn_range hfm hf n
  have hbound (n : ℕ) (z : Ω) : |fn n z| ≤ 2*C := by
    have hh := SimpleFunc.norm_approxOn_zero_le hfm (s:=range f∪{0}) (by simp) z n
    simp only [Real.norm_eq_abs] at hh
    exact hh.trans (by linarith [hb z])
  have ht (z : Ω) : Tendsto (fun n=>fn n z) atTop (𝓝 (f z)) :=
    SimpleFunc.tendsto_approxOn hfm (by simp) (subset_closure (by simp))
  have hlim := Λ.continuous.tendsto (hf.toLp f) |>.comp
    (SimpleFunc.tendsto_approxOn_range_Lp hq hfm hf)
  have hi := tendsto_integral_of_dominated_convergence (μ:=μ) (fun z=>2*C*|D z|)
    (fun n=>(hD.aestronglyMeasurable.mul (fn n).aestronglyMeasurable))
    (hD.abs.const_mul (2*C))
    (fun n=>ae_of_all _ (fun z=>by
      simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hbound n z) (abs_nonneg (D z))]))
    (ae_of_all _ (fun z=>(ht z).const_mul (D z)))
  have he (n : ℕ) : Λ ((hn n).toLp (fn n))=∫ z,D z*fn n z ∂μ :=
    lpFunctional_simple_representation μ q Λ D hD hset (fn n) (hn n)
  exact tendsto_nhds_unique (hlim.congr' (Eventually.of_forall he)) hi

end
end LSV
