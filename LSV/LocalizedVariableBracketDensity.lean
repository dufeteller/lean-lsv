import LSV.LocalizedVariableBracketStepEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
/-- Bounded sectionwise a.e. convergence also converges in every integrable
random weighted quadratic energy. -/
theorem bounded_fields_weighted_square_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν]
    (Fn : ℕ→ℝ→Ω→ℝ) (F : ℝ→Ω→ℝ)
    (hm : ∀n,Measurable (fun w:ℝ×Ω=>Fn n w.1 w.2))
    (hF : Measurable (fun w:ℝ×Ω=>F w.1 w.2))
    (C : ℝ) (hC : 0≤C) (hb : ∀n s ω,|Fn n s ω|≤C) (hbF : ∀s ω,|F s ω|≤C)
    (θ : ℝ→Ω→ℝ) (hθm : Measurable (fun z:ℝ×Ω=>θ z.1 z.2))
    (hθ : Integrable (fun z:Ω×ℝ=>θ z.2 z.1) (μ.prod ν))
    (hc : ∀ω,∀ᵐs∂ν,Tendsto (fun n=>Fn n s ω) atTop (𝓝 (F s ω))) :
    Tendsto (fun n=>∫ω,(∫s,(Fn n s ω-F s ω)^2*θ s ω ∂ν) ∂μ) atTop (𝓝 0) := by
  let E:=fun n s ω=>(Fn n s ω-F s ω)^2
  have hEm (n:ℕ) : Measurable (fun w:ℝ×Ω=>E n w.1 w.2):=
    ((hm n).sub hF).pow_const 2
  have hEn (n:ℕ) (s:ℝ) (ω:Ω) : 0≤E n s ω:=sq_nonneg _
  have hEb (n:ℕ) (s:ℝ) (ω:Ω) : E n s ω≤4*C^2 := by
    have hd:|Fn n s ω-F s ω|≤C+C:=(abs_sub _ _).trans (add_le_add (hb n s ω) (hbF s ω))
    calc
      _≤(C+C)^2:=by simpa only [E,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
      _=4*C^2:=by ring
  have hbound (n:ℕ) (s:ℝ) (ω:Ω) : ‖E n s ω*θ s ω‖≤4*C^2*|θ s ω| := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hEn n s ω)]
    exact mul_le_mul_of_nonneg_right (hEb n s ω) (abs_nonneg _)
  have hi (n:ℕ) (ω:Ω) (hω:Integrable (θ · ω) ν) :
      Integrable (fun s=>E n s ω*θ s ω) ν :=
    hω.bdd_mul ((hEm n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ (fun s=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (hEn n s ω)];exact hEb n s ω))
  have ht (ω:Ω) (hω:Integrable (θ · ω) ν) :
      Tendsto (fun n=>∫s,E n s ω*θ s ω ∂ν) atTop (𝓝 0) := by
    have h:=tendsto_integral_of_dominated_convergence
      (μ:=ν) (F:=fun n s=>E n s ω*θ s ω) (f:=fun _=>(0:ℝ))
      (fun s=>4*C^2*|θ s ω|)
      (fun n=>(((hEm n).mul hθm).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (hω.abs.const_mul _) (fun n=>ae_of_all _ (fun s=>hbound n s ω)) ?_
    · simpa only [integral_zero] using h
    · filter_upwards [hc ω] with s hs
      simpa only [E,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul] using
        (((hs.sub_const (F s ω)).pow 2).mul_const (θ s ω))
  have hIb (n:ℕ) (ω:Ω) (hω:Integrable (θ · ω) ν) :
      ‖∫s,E n s ω*θ s ω ∂ν‖≤4*C^2*(∫s,|θ s ω| ∂ν) := by
    calc
      _≤∫s,‖E n s ω*θ s ω‖ ∂ν:=norm_integral_le_integral_norm _
      _≤∫s,4*C^2*|θ s ω| ∂ν:=integral_mono_ae (hi n ω hω).norm (hω.abs.const_mul _)
        (ae_of_all _ (fun s=>hbound n s ω))
      _= _:=integral_const_mul _ _
  have h:=tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n ω=>∫s,E n s ω*θ s ω ∂ν) (f:=fun _=>(0:ℝ))
    (fun ω=>4*C^2*(∫s,|θ s ω| ∂ν))
    (fun n=>((hEm n).mul hθm).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
    (hθ.abs.integral_prod_left.const_mul _) (fun n=>hθ.prod_right_ae.mono (fun ω hω=>hIb n ω hω))
    (hθ.prod_right_ae.mono ht)
  simpa only [integral_zero] using h

namespace OriginalLSVCoefficientValues

/-- Delayed predictable averages converge in the genuine weighted energy
for every integrable random bracket density. No bound or inverse bound on
the bracket density, and no time continuity of the integrand, is used. -/
theorem predictablePastAverage_variableBracket_energy_tendsto
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (U : Icc (0:ℝ) d.T→Ω→ℝ) (hU : IsStronglyProgressive ℱ U)
    (C : ℝ) (hC : 0≤C) (hb : ∀s ω,|U s ω|≤C)
    (θ : ℝ→Ω→ℝ) (hθm : Measurable (fun z:ℝ×Ω=>θ z.1 z.2))
    (hθ : Integrable (fun z:Ω×ℝ=>θ z.2 z.1) (μ.prod (volume.restrict (Ioc 0 d.T)))) :
    Tendsto (fun n=>∫ω,(∫s in Ioc 0 d.T,
      (d.uniformStepField n (d.predictablePastAverage hT.le U n) s ω-
        d.progressiveRealExtension hT.le U s ω)^2*θ s ω) ∂μ) atTop (𝓝 0) := by
  let F:=d.progressiveRealExtension hT.le U
  let Fn:=fun n=>d.uniformStepField n (d.predictablePastAverage hT.le U n)
  apply bounded_fields_weighted_square_tendsto μ (volume.restrict (Ioc 0 d.T)) Fn F
    (fun n=>d.uniformStepField_measurable n _ (fun k=>
      ((d.predictablePastAverage_adapted hT.le ℱ U hU n k).mono (ℱ.le _)).measurable))
    (d.progressiveRealExtension_measurable hT.le ℱ U hU) C hC
    (fun n s ω=>d.predictablePastAverage_bound hT U C hC hb n _ ω)
    (fun s ω=>hb _ ω) θ hθm hθ
  exact fun ω=>d.predictablePastAverage_ae_tendsto hT ℱ U hU C hC hb ω

end OriginalLSVCoefficientValues
end
end LSV
