import LSV.Classical.OriginalWholeSpacePriceExpectation
import LSV.NonnegativeLocalSupermartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Once a process with the constructed marginals and the local price
martingale property has been reconstructed, the price is a true martingale.
Both integrability and constant expectation are derived from the SAME curve
C. This intermediate theorem still requires the process and its local
martingale property; it does not claim to perform superposition or Itô's
formula. Only the initial first price moment is required. -/
theorem WholeSpaceDensityCurve.price_martingale
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} [Fact ((0:ℝ)≤d.T)]
    {lam : ℝ} {hlam : 0≤lam} {μ₀ : ProbabilityMeasure (ℝ×ℝ)}
    (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp z.1) (μ₀:Measure (ℝ×ℝ)))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (Z : Icc (0:ℝ) d.T→Ω→ℝ×ℝ) (hZa : StronglyAdapted ℱ Z)
    (hLaw : ∀t,μ.map (Z t)=(C.law t.1:Measure (ℝ×ℝ)))
    (hlocal : Locally (fun Y=>Martingale Y ℱ μ) ℱ
      (fun t ω=>Real.exp (Z t ω).1) μ) :
    Martingale (fun t ω=>Real.exp (Z t ω).1) ℱ μ := by
  have hp:=C.price_expectation K hK D DD hDm hDDm hb hsec hc hi₀
  have hf : Continuous (fun z : ℝ×ℝ=>Real.exp z.1):=
    Real.continuous_exp.comp continuous_fst
  have hZm (t : Icc (0:ℝ) d.T) : Measurable (Z t):=
    ((hZa t).mono (ℱ.le t)).measurable
  have hi (t : Icc (0:ℝ) d.T) : Integrable (fun ω=>Real.exp (Z t ω).1) μ := by
    have hh:=(hp t.1 t.2).1
    rw [←hLaw t] at hh
    exact (integrable_map_measure hf.aestronglyMeasurable (hZm t).aemeasurable).mp hh
  have he (t : Icc (0:ℝ) d.T) : (∫ω,Real.exp (Z t ω).1 ∂μ)=
      ∫z,Real.exp z.1 ∂(μ₀:Measure (ℝ×ℝ)) := by
    rw [←integral_map (hZm t).aemeasurable hf.aestronglyMeasurable,hLaw t]
    exact (hp t.1 t.2).2
  exact nonnegative_local_martingale_of_constant_expectation μ ℱ _
    (fun t=>hf.comp_stronglyMeasurable (hZa t)) hi
    (fun _ _=>(Real.exp_pos _).le) hlocal (fun s t _=>(he t).trans (he s).symm)

end OriginalLSVCoefficientValues
end
end LSV
