import LSV.Classical.OriginalWholeSpaceLaw
import LSV.Classical.OriginalUniformGaussian
import LSV.ContinuousLawMomentConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A uniform nonnegative continuous moment passes to a narrow limit.
Integrability of the limiting observable is a conclusion. -/
theorem probability_continuous_nonnegative_moment_bound {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (P : ProbabilityMeasure X) (Pn : ℕ→ProbabilityMeasure X)
    (hp : Tendsto Pn atTop (𝓝 P)) (f : X→ℝ) (hf : Continuous f)
    (hf0 : ∀x,0≤f x) (B : ℝ) (hB : 0≤B)
    (hb : ∀n,Integrable f (Pn n:Measure X) ∧ (∫x,f x ∂(Pn n:Measure X))≤B) :
    Integrable f (P:Measure X) ∧ (∫x,f x ∂(P:Measure X))≤B := by
  have hl := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ:=(P:Measure X)) (μs:=fun n=>(Pn n:Measure X)) (f:=f) hf hf0
    (fun G hG=>ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp hG)
  have hb' (n) : (∫⁻x,ENNReal.ofReal (f x) ∂(Pn n:Measure X))≤ENNReal.ofReal B := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hb n).1 (ae_of_all _ hf0)]
    exact ENNReal.ofReal_le_ofReal (hb n).2
  have hlim := hl.trans (liminf_le_of_frequently_le' (Frequently.of_forall hb'))
  have hi : Integrable f (P:Measure X) := by
    refine ⟨hf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf0 _)] using
      lt_of_le_of_lt hlim ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf0)] at hlim
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hlim

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The actual limiting curve retains a Gaussian factor moment at EVERY
time. The initial assumption is exactly the Gaussian moment already used
in the G0 construction; there is no initial price moment. -/
theorem uniform_factor_gaussian_moment (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ))) :
    ∃κ B : ℝ,0<κ ∧ 0≤B ∧ ∀t∈Icc 0 d.T,
      Integrable (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) (C.law t:Measure (ℝ×ℝ)) ∧
      (∫z,Real.exp (κ*z.2^2) ∂(C.law t:Measure (ℝ×ℝ)))≤B := by
  obtain ⟨κ,B,hκ,hB,hbudget⟩:=d.classical_actual_uniform_gaussian hT lam hlampos μ₀ hi₀
  refine ⟨κ,B,hκ,hB,?_⟩
  intro t ht
  have hp : Tendsto (fun n=>d.periodicEntropyFamilyLaw hT lam hlam μ₀ (C.subsequence n) t)
      atTop (𝓝 (C.law t)) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    (fun f=>(C.law_limit f).tendsto_at ⟨t,ht⟩)
  apply probability_continuous_nonnegative_moment_bound (C.law t) _ hp
    (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) (by fun_prop) (fun _=>(Real.exp_pos _).le) B hB
  intro n
  let k:=C.subsequence n
  let g:=d.classicalScalarCurve hT k lam hlam μ₀
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  have hb:=(hbudget k (F.systems k) (F.limit k)).1 t ht
  have hm:=centeredTorusRepresentative_measurable g.initial.Lx g.initial.Ly
  have hf : StronglyMeasurable (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) :=
    (show Continuous (fun z : ℝ×ℝ=>Real.exp (κ*z.2^2)) by fun_prop).stronglyMeasurable
  change Integrable _ (Measure.map (centeredTorusRepresentative g.initial.Lx g.initial.Ly) _) ∧ _
  constructor
  · exact (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mpr hb.1
  · change (∫z,Real.exp (κ*z.2^2) ∂Measure.map
        (centeredTorusRepresentative g.initial.Lx g.initial.Ly) _)≤B
    rw [integral_map_of_stronglyMeasurable hm hf]
    exact hb.2

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
