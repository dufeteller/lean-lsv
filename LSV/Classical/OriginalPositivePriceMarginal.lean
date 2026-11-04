import LSV.Classical.OriginalGlobalCalibration
import LSV.Classical.OriginalWholeSpaceMarginalConvergence
import LSV.SpatialDensityMarginal
import LSV.ScalarEulerPositiveGaussianDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The price marginal of the SAME joint curve has a Borel density that
is strictly positive at every point at every positive time. The scalar
parametrix and its positivity are constructed, not assumed. -/
theorem WholeSpaceDensityCurve.exists_positive_price_density
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ q : ℝ×ℝ→ℝ,Measurable q ∧
      (∀ t∈Ioc 0 d.T,∀ x,0<q (t,x)) ∧
      (∀ t∈Ioc 0 d.T,((C.law t).map Prod.fst : Measure ℝ)=
        volume.withDensity (fun x=>ENNReal.ofReal (q (t,x)))) := by
  obtain ⟨P,_,_,_,_,_,_,hqlim,L,rep,_,hmix,_,_,_,_,_,_⟩:=
    d.scalarEuler_exists_positive_gaussian_density hT lam hlam μ₀ D DD K hK hDm hDDm hb hsec hc
  refine ⟨scalarParametrixInitialMixture rep.coefficient (scalarPathMarginal d.T hT.le P 0),
    hmix.1,hmix.2.1,?_⟩
  intro t ht
  rw [C.price_marginal_of_scalar_limit _ hqlim t ⟨ht.1.le,ht.2⟩]
  exact (hmix.2.2.1 t ht).2.2.2.symm

/-- The literal factor integral of the SAME strong joint density is
strictly positive a.e. in time-price. This discharges the marginal
positivity input in calibrated-flux convergence. -/
theorem WholeSpaceDensityCurve.factorIntegral_positive_ae
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∀ᵐ tx ∂((compactTimeMeasure d.T).prod (volume : Measure ℝ)),
      0<wholeSpaceFactorIntegral C.density tx := by
  obtain ⟨q,hqm,hqpos,hqrep⟩:=C.exists_positive_price_density K hK D DD hDm hDDm hb hsec hc
  have htime : ∀ᵐ t ∂compactTimeMeasure d.T,t∈Ioc 0 d.T:=by
    rw [compactTimeMeasure_eq_active]
    exact ae_restrict_mem measurableSet_Ioc
  have hslice : ∀ᵐ t ∂compactTimeMeasure d.T,∀ᵐ x ∂volume,
      0<wholeSpaceFactorIntegral C.density (t,x) := by
    filter_upwards [C.density_slices,C.integrable.prod_right_ae,htime] with t ht hpi htt
    have hpos : ∀ᵐ z ∂(volume : Measure (ℝ×ℝ)),0≤C.density (t,z):=
      ae_of_all _ (fun z=>C.nonnegative (t,z))
    have hmap := congrArg (fun ν : Measure (ℝ×ℝ)=>ν.map Prod.fst) ht
    have he : volume.withDensity (fun x=>ENNReal.ofReal (∫ y,C.density (t,(x,y)) ∂volume))=
        volume.withDensity (fun x=>ENNReal.ofReal (q (t,x))) := by
      rw [←spatial_density_map_fst (fun z=>C.density (t,z)) hpi hpos,←hmap]
      simpa only [ProbabilityMeasure.toMeasure_map] using hqrep t htt
    have hqae := (withDensity_eq_iff_of_sigmaFinite hpi.integral_prod_left.aemeasurable.ennreal_ofReal
      ((hqm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable)).mp he
    filter_upwards [hqae] with x hx
    have hnon : 0≤∫ y,C.density (t,(x,y)) ∂volume:=integral_nonneg (fun y=>C.nonnegative (t,(x,y)))
    have hreal : (∫ y,C.density (t,(x,y)) ∂volume)=q (t,x):=
      (ENNReal.ofReal_eq_ofReal_iff hnon (hqpos t htt x).le).mp hx
    change 0<∫ y,C.density (t,(x,y)) ∂volume
    rw [hreal]
    exact hqpos t htt x
  have hm : Measurable (wholeSpaceFactorIntegral C.density):=by
    have hh : Measurable (fun w : (ℝ×ℝ)×ℝ=>C.density (w.1.1,(w.1.2,w.2))):=
      C.measurable.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const hm)).mpr hslice

end OriginalLSVCoefficientValues
end
end LSV
