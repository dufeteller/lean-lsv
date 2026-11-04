import LSV.Classical.OriginalPositivePriceMarginal
import LSV.ScalarCalibratedPriceExpectation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The price expectation of the SAME joint curve is constant at every
time. Only the initial first exponential moment is requested for this
conclusion; no higher price moment is used in constructing the curve. -/
theorem WholeSpaceDensityCurve.price_expectation
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp z.1) (μ₀:Measure (ℝ×ℝ))) :
    ∀t∈Icc 0 d.T,Integrable (fun z : ℝ×ℝ=>Real.exp z.1) (C.law t:Measure (ℝ×ℝ)) ∧
      (∫z,Real.exp z.1 ∂(C.law t:Measure (ℝ×ℝ)))=
        (∫z,Real.exp z.1 ∂(μ₀:Measure (ℝ×ℝ))) := by
  obtain ⟨P,_,_,_,hP0,hcurve,_,hqlim,L,rep,_,hmix,_,_,_,_,_,_⟩:=
    d.scalarEuler_exists_positive_gaussian_density hT lam hlam μ₀ D DD K hK hDm hDDm hb hsec hc
  let q:=scalarPathMarginal d.T hT.le P
  have hiq₀ : Integrable Real.exp (q 0:Measure ℝ) := by
    dsimp only [q]
    rw [hP0,ProbabilityMeasure.toMeasure_map]
    exact (integrable_map_measure Real.continuous_exp.aestronglyMeasurable
      measurable_fst.aemeasurable).mpr hi₀
  have hab (t : ℝ) (ht : t∈Icc 0 d.T) (x : ℝ) : |d.a (t,x)|≤d.amax := by
    rw [abs_of_pos (d.amin_pos.trans_le (d.a_bounds t ht x).1)]
    exact (d.a_bounds t ht x).2
  have hprice:=scalar_gaussian_price_expectation q d.a rep.coefficient d.T d.amax hT.le
    d.a_measurable (d.amin_pos.le.trans d.amin_le_amax) hab hcurve hmix hiq₀
  have hmap (t : ℝ) (ht : t∈Icc 0 d.T) :
      (C.law t:Measure (ℝ×ℝ)).map Prod.fst=(q t:Measure ℝ) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg (fun z : ProbabilityMeasure ℝ=>(z:Measure ℝ))
        (C.price_marginal_of_scalar_limit q hqlim t ht)
  have hint (t : ℝ) (ht : t∈Icc 0 d.T) :
      (∫z,Real.exp z.1 ∂(C.law t:Measure (ℝ×ℝ)))=(∫x,Real.exp x ∂(q t:Measure ℝ)) := by
    rw [←hmap t ht]
    exact (integral_map measurable_fst.aemeasurable Real.continuous_exp.aestronglyMeasurable).symm
  intro t ht
  have hiq:= (hprice t ht).1
  rw [←hmap t ht] at hiq
  refine ⟨(integrable_map_measure Real.continuous_exp.aestronglyMeasurable
    measurable_fst.aemeasurable).mp hiq,?_⟩
  rw [hint t ht,(hprice t ht).2,←hint 0 ⟨le_rfl,hT.le⟩,C.initial]

end OriginalLSVCoefficientValues
end
end LSV
