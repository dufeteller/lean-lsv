import LSV.Classical.OriginalWholeSpaceLaw
import LSV.ScalarEulerAnalyticIdentification

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Calibration holds at every time, not merely for the occupation
measure. The scalar convergence hypothesis is a generic input here and is
discharged by the actual scalar construction in the terminal theorem below. -/
theorem WholeSpaceDensityCurve.price_marginal_of_scalar_limit
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (q : ℝ→ProbabilityMeasure ℝ)
    (hqlim : ∀ f : ℝ→ᵇℝ,TendstoUniformly
      (fun n (t : Icc (0:ℝ) d.T)=>∫ x,f x
        ∂(d.scalarCenteredLaw hT n lam hlam μ₀ t t.property : Measure ℝ))
      (fun t=>∫ x,f x ∂(q t : Measure ℝ)) atTop) :
    ∀ t∈Icc 0 d.T,(C.law t).map Prod.fst=q t := by
  intro t ht
  have hJ : Tendsto (fun n=>d.periodicEntropyFamilyLaw hT lam hlam μ₀ (C.subsequence n) t)
      atTop (𝓝 (C.law t)):=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
        (fun f=>(C.law_limit f).tendsto_at ⟨t,ht⟩)
  have hmap:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hJ continuous_fst
  have he (n) : (d.periodicEntropyFamilyLaw hT lam hlam μ₀ n t).map Prod.fst=
      d.scalarCenteredLaw hT n lam hlam μ₀ t ht := by
    let F:=d.periodicEntropyFamily hT lam hlam μ₀
    exact d.original_centered_price_marginal hT n lam hlam μ₀ (F.systems n) (F.limit n) t ht
  simp_rw [he] at hmap
  apply tendsto_nhds_unique hmap
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    (fun f=>((hqlim f).tendsto_at ⟨t,ht⟩).comp C.strictMono.tendsto_atTop)

/-- The joint density/curve is constructed together with an actual scalar
Itô diffusion on continuous paths. Their price laws agree at EVERY time.
The spatial continuity premise is exactly the book's choice of H1
representatives, alongside the same weak derivatives and bounds. -/
theorem original_whole_space_calibrated_curve
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ C : d.WholeSpaceDensityCurve hT lam hlam.le μ₀,
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),
      HasScalarScoreDensityCurve (scalarPathMarginal d.T hT.le P) d.a d.T ∧
      (∀ t∈Icc 0 d.T,(C.law t).map Prod.fst=scalarPathMarginal d.T hT.le P t) ∧
    ∃ W : Icc (0:ℝ) d.T→C(Icc (0:ℝ) d.T,ℝ)→ℝ,
      FiniteHorizonBrownian d.T hT.le (P : Measure _) (scalarNaturalPathFiltration d.T) W ∧
      d.IsScalarItoSolution hT.le (P : Measure _) (scalarNaturalPathFiltration d.T) W id := by
  obtain ⟨C⟩:=d.original_whole_space_density_curve hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec
  obtain ⟨P,_,_,_,_,hcurve,hqlim,W,hW,_,_,_,hIto⟩:=
    d.scalarEuler_exists_identified_analytic_curve hT lam hlam.le μ₀ D DD K hK hDm hDDm hb hsec hc
  exact ⟨C,P,hcurve,C.price_marginal_of_scalar_limit _ hqlim,W,hW,hIto⟩

end OriginalLSVCoefficientValues
end
end LSV
