import LSV.ScalarContinuousPathLimit
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarClip (R x : ℝ) : ℝ := max (-R) (min R x)

theorem scalarClip_bound (R : ℝ) (hR : 0≤R) (x : ℝ) : |scalarClip R x|≤R := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem scalarClip_error (R : ℝ) (hR : 0<R) (x : ℝ) :
    |x-scalarClip R x|≤x^2/R := by
  unfold scalarClip
  rcases le_total x (-R) with hx|hx
  · rw [min_eq_right (by linarith),max_eq_left hx,abs_of_nonpos (by linarith)]
    apply (le_div_iff₀ hR).mpr
    nlinarith [sq_nonneg (x+R)]
  · rcases le_total x R with hx'|hx'
    · rw [min_eq_right hx',max_eq_right hx,sub_self,abs_zero]
      positivity
    · rw [min_eq_left hx',max_eq_right (by linarith),abs_of_nonneg (by linarith)]
      apply (le_div_iff₀ hR).mpr
      nlinarith [sq_nonneg (x-R)]

theorem scalarClip_integral_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f 2 μ)
    (C R : ℝ) (hR : 0<R) (hC : (∫ z,(f z)^2 ∂μ)≤C) :
    |(∫ z,f z ∂μ)-(∫ z,scalarClip R (f z) ∂μ)|≤C/R := by
  have hclip : Integrable (fun z=>scalarClip R (f z)) μ := by
    apply Integrable.mono' (integrable_const R)
      ((show Continuous (scalarClip R) by unfold scalarClip; fun_prop).comp_aestronglyMeasurable
        hf.aestronglyMeasurable)
    exact ae_of_all _ (fun z=>scalarClip_bound R hR.le (f z))
  rw [← integral_sub (hf.integrable (by norm_num)) hclip]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hb := integral_mono_ae (((hf.integrable (by norm_num)).sub hclip).norm)
    (hf.integrable_sq.div_const R) (ae_of_all _ (fun z=>scalarClip_error R hR (f z)))
  rw [integral_div] at hb
  exact hb.trans (div_le_div_of_nonneg_right hC hR.le)

/-- Narrow convergence plus a common second-moment bound passes expectations
of an unbounded continuous function. Both integrability and the bound for the
limit measure are proved by Portmanteau. -/
theorem probability_integral_tendsto_of_second_moment {Ω : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace Ω] [BorelSpace Ω]
    (P : ProbabilityMeasure Ω) (Pn : ℕ → ProbabilityMeasure Ω)
    (hp : Tendsto Pn atTop (𝓝 P)) (f : Ω → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : 0≤C)
    (hb : ∀ n,(∫⁻ z,ENNReal.ofReal ((f z)^2) ∂(Pn n:Measure Ω))≤ENNReal.ofReal C) :
    Tendsto (fun n=>∫ z,f z ∂(Pn n:Measure Ω)) atTop (𝓝 (∫ z,f z ∂(P:Measure Ω))) := by
  have hlim : (∫⁻ z,ENNReal.ofReal ((f z)^2) ∂(P:Measure Ω))≤ENNReal.ofReal C := by
    have hl := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μ:=(P:Measure Ω)) (μs:=fun n=>(Pn n:Measure Ω)) (f:=fun z=>(f z)^2)
      (hf.pow 2) (fun z=>sq_nonneg _)
      (fun G hG=>ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp hG)
    exact hl.trans (liminf_le_of_frequently_le' (Frequently.of_forall hb))
  have hlp (Q : ProbabilityMeasure Ω)
      (hq : (∫⁻ z,ENNReal.ofReal ((f z)^2) ∂(Q:Measure Ω))≤ENNReal.ofReal C) :
      MemLp f 2 (Q:Measure Ω) ∧ (∫ z,(f z)^2 ∂(Q:Measure Ω))≤C := by
    have hi : Integrable (fun z=>(f z)^2) (Q:Measure Ω) := by
      refine ⟨(hf.pow 2).aestronglyMeasurable,?_⟩
      rw [hasFiniteIntegral_iff_norm]
      simp only [Real.norm_eq_abs,abs_pow,sq_abs]
      exact lt_of_le_of_lt hq ENNReal.ofReal_lt_top
    refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi,?_⟩
    have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun z=>sq_nonneg (f z)))
    rw [← he] at hq
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hq
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let R := 1+8*C/ε
  have hR : 0<R := by dsimp [R]; positivity
  have heR : C/R<ε/4 := by
    apply (div_lt_iff₀ hR).mpr
    have he : ε*R=ε+8*C := by dsimp [R]; field_simp
    nlinarith
  let F : Ω →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z=>scalarClip R (f z)) (by unfold scalarClip; fun_prop) R
    (fun z=>scalarClip_bound R hR.le (f z))
  have ht := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).continuousAt.tendsto.comp hp
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have h1 := scalarClip_integral_error (Pn n:Measure Ω) f (hlp (Pn n) (hb n)).1 C R hR
    (hlp (Pn n) (hb n)).2
  have h2 := scalarClip_integral_error (P:Measure Ω) f (hlp P hlim).1 C R hR (hlp P hlim).2
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  change |(∫ z,scalarClip R (f z) ∂(Pn n:Measure Ω))-
    (∫ z,scalarClip R (f z) ∂(P:Measure Ω))|<ε/2 at h3
  have ht1 := abs_sub_le (∫ z,f z ∂(Pn n:Measure Ω))
    (∫ z,scalarClip R (f z) ∂(Pn n:Measure Ω)) (∫ z,f z ∂(P:Measure Ω))
  have ht2 := abs_sub_le (∫ z,scalarClip R (f z) ∂(Pn n:Measure Ω))
    (∫ z,scalarClip R (f z) ∂(P:Measure Ω)) (∫ z,f z ∂(P:Measure Ω))
  rw [abs_sub_comm (∫ z,scalarClip R (f z) ∂(P:Measure Ω))] at ht2
  linarith

end
end LSV
