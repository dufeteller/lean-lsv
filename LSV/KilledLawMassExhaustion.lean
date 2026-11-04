import LSV.DominatedOccupationExitBudget
import Mathlib.MeasureTheory.Measure.Sub

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace LSV
noncomputable section

/-- Domination and a small mass deficit control every bounded measurable
test. In particular identification of a dominated law needs no density. -/
theorem dominated_subprobability_test_bound {Ω : Type*} [MeasurableSpace Ω]
    (q : ProbabilityMeasure Ω) (ν : Measure Ω) (hν : ν≤(q:Measure Ω))
    (f : Ω→ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hb : ∀z,|f z|≤B) :
    |(∫z,f z ∂ν)-(∫z,f z ∂(q:Measure Ω))|≤B*(1-ν.real univ) := by
  letI : IsFiniteMeasure ν:=isFiniteMeasure_of_le (q:Measure Ω) hν
  let ρ:Measure Ω:=(q:Measure Ω)-ν
  have hρ:ρ≤(q:Measure Ω):=Measure.sub_le
  letI : IsFiniteMeasure ρ:=isFiniteMeasure_of_le (q:Measure Ω) hρ
  have hsum:ρ+ν=(q:Measure Ω):=Measure.sub_add_cancel_of_le hν
  have hfi : Integrable f (q:Measure Ω):=by
    apply (integrable_const B).mono' hf.aestronglyMeasurable
    exact ae_of_all _ (fun z=>by simpa only [Real.norm_eq_abs] using hb z)
  have hfm : (∫z,f z ∂(q:Measure Ω))=(∫z,f z ∂ρ)+(∫z,f z ∂ν):=by
    rw [←hsum,integral_add_measure (hfi.mono_measure hρ) (hfi.mono_measure hν)]
  have hm : ρ.real univ+ν.real univ=1:=by
    have he:=integral_add_measure (integrable_const (μ:=ρ) (1:ℝ))
      (integrable_const (μ:=ν) (1:ℝ))
    rw [hsum] at he
    simpa only [integral_const,smul_eq_mul,mul_one,probReal_univ] using he.symm
  rw [hfm]
  have he : (∫z,f z ∂ν)-((∫z,f z ∂ρ)+(∫z,f z ∂ν))=-(∫z,f z ∂ρ):=by ring
  rw [he,abs_neg]
  calc
    _≤∫z,|f z| ∂ρ:=by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _≤∫_ : Ω,B ∂ρ:=integral_mono (hfi.mono_measure hρ).abs (integrable_const B) hb
    _=B*(1-ν.real univ):=by simp only [integral_const,smul_eq_mul]; nlinarith

/-- Quantitative exhaustion for actual killed-law candidates. The two
upstream obligations are stated explicitly: domination of the living law
and its occupation, and Dynkin's identity for the constructed cutoff.
The mass conclusion is derived and is not a hypothesis. -/
theorem killed_law_mass_deficit_bound
    (μ₀ q : ProbabilityMeasure (ℝ×ℝ)) (ν : Measure (ℝ×ℝ)) (hν:ν≤(q:Measure (ℝ×ℝ)))
    (μ η : Measure (ℝ×(ℝ×ℝ))) (hη:η≤μ)
    (c : Fin 5→ℝ×(ℝ×ℝ)→ℝ) (hc:∀i,Integrable (c i) μ)
    (B : ℝ) (hB:0≤B)
    (hb:∀m i z,|spatialDifferentialJet (spatialSmoothCutoff m) i z|≤B/((m:ℝ)+1))
    (m:ℕ)
    (hDynkin:(∫z,spatialSmoothCutoff m z ∂ν)=
      (∫z,spatialSmoothCutoff m z ∂(μ₀:Measure (ℝ×ℝ)))+
        ∫w,spatialLinearGenerator c (spatialSmoothCutoff m) w ∂η) :
    0≤1-ν.real univ ∧
      1-ν.real univ≤1-(∫z,spatialSmoothCutoff m z ∂(μ₀:Measure (ℝ×ℝ)))+
        B/((m:ℝ)+1)*(∑i : Fin 5,∫w,|c i w| ∂μ) := by
  letI : IsFiniteMeasure ν:=isFiniteMeasure_of_le (q:Measure (ℝ×ℝ)) hν
  have hm : ν.real univ≤1:=by
    have hh:=integral_mono_measure hν (ae_of_all _ (fun _=>show (0:ℝ)≤1 by norm_num))
      (integrable_const (μ:=(q:Measure (ℝ×ℝ))) (1:ℝ))
    simpa only [integral_const,smul_eq_mul,mul_one,probReal_univ] using hh
  have hχ : Integrable (spatialSmoothCutoff m) ν:=by
    apply (integrable_const (1:ℝ)).mono' (spatialSmoothCutoff_smooth m).continuous.aestronglyMeasurable
    exact ae_of_all _ (fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (spatialSmoothCutoff_bounds m z).1]
      exact (spatialSmoothCutoff_bounds m z).2)
  have hχle : (∫z,spatialSmoothCutoff m z ∂ν)≤ν.real univ:=by
    have hh:=integral_mono hχ (integrable_const (1:ℝ)) (fun z=>(spatialSmoothCutoff_bounds m z).2)
    simpa only [integral_const,smul_eq_mul,mul_one] using hh
  have hgen:=(dominated_occupation_cutoff_generator_bound μ η hη c hc B hB hb m).2
  have hlow:=neg_le_abs (∫w,spatialLinearGenerator c (spatialSmoothCutoff m) w ∂η)
  exact ⟨sub_nonneg.mpr hm,by linarith⟩

/-- Once the bounded-domain comparison gives dominated killed laws, their
masses exhaust one and every bounded measurable test converges to the target
law. This is the non-explosion/identification implication, without an initial
position moment and without assuming equality of any target marginal. -/
theorem killed_laws_exhaust_dominated_probability
    (μ₀ q : ProbabilityMeasure (ℝ×ℝ))
    (ν : ℕ→Measure (ℝ×ℝ)) (hν:∀n,ν n≤(q:Measure (ℝ×ℝ)))
    (μ : Measure (ℝ×(ℝ×ℝ))) (η:ℕ→Measure (ℝ×(ℝ×ℝ))) (hη:∀n,η n≤μ)
    (c : Fin 5→ℝ×(ℝ×ℝ)→ℝ) (hc:∀i,Integrable (c i) μ)
    (hDynkin:∀n,(∫z,spatialSmoothCutoff n z ∂ν n)=
      (∫z,spatialSmoothCutoff n z ∂(μ₀:Measure (ℝ×ℝ)))+
        ∫w,spatialLinearGenerator c (spatialSmoothCutoff n) w ∂η n) :
    Tendsto (fun n=>1-(ν n).real univ) atTop (𝓝 0) ∧
    ∀ (f : ℝ×ℝ→ℝ),Measurable f→(∃B:ℝ,0≤B ∧ ∀z,|f z|≤B)→
      Tendsto (fun n=>∫z,f z ∂ν n) atTop (𝓝 (∫z,f z ∂(q:Measure (ℝ×ℝ)))) := by
  obtain ⟨B,hB,hb⟩:=spatialSmoothCutoff_differential_budget
  have hbound (n:ℕ):=killed_law_mass_deficit_bound μ₀ q (ν n) (hν n) μ (η n) (hη n) c hc B hB hb n (hDynkin n)
  have hcost : Tendsto (fun n:ℕ=>B/((n:ℝ)+1)*(∑i : Fin 5,∫w,|c i w| ∂μ)) atTop (𝓝 0):=by
    have hh:=(tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).mul_const
      (∑i : Fin 5,∫w,|c i w| ∂μ)
    simpa only [mul_zero,zero_mul,mul_one_div] using hh
  have hmass : Tendsto (fun n=>1-(ν n).real univ) atTop (𝓝 0):=
    squeeze_zero (fun n=>(hbound n).1) (fun n=>(hbound n).2)
      (by simpa only [zero_add] using (spatialSmoothCutoff_initial_deficit_tendsto μ₀).add hcost)
  refine ⟨hmass,?_⟩
  rintro f hf ⟨A,hA,ha⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun n=>norm_nonneg _)
    (fun n=>by simpa only [Real.norm_eq_abs] using dominated_subprobability_test_bound q (ν n) (hν n) f hf A hA ha)
    (by simpa only [mul_zero] using hmass.const_mul A)

end
end LSV
