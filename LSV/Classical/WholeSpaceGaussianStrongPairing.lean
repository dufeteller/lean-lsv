import LSV.Classical.WholeSpaceGaussianFluxJets
import LSV.Classical.WholeSpaceGaussianFokkerPlanck
import LSV.SpatialGaussianJetPairing

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The real integrable adjoint source pairs with every compact smooth
test as the already proved forward equation. This is derived by genuine
spatial integration by parts, not postulated as an extra weak identity. -/
theorem timeGaussianStrongSource_test_pairing (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∀ᵐt∂compactTimeMeasure d.T,
      (∫z,φ z*C.timeGaussianStrongSource ε (t,z))=
        (∫z,C.timeGaussianHeatPairing ε φ (t,z))+
          ∫z,C.timeGaussianFluxPairing ε φ (t,z) := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianLawWeight_jet_uniform_L1 ε hε
  obtain ⟨P,hP⟩:=hφ.continuous.bounded_above_of_compact_support hc
  filter_upwards [C.generatorCoefficientVector_integrable_slices H,ae_restrict_mem measurableSet_Icc]
    with t hf ht
  let A:=ε*(1+t)
  have hlo : ε≤A:=by dsimp [A];nlinarith [ht.1]
  have hA : 0<A:=hε.trans_le hlo
  let f : Fin 4→ℝ×ℝ→ℝ:=fun i y=>C.generatorCoefficientVector i (t,y)
  have hfm (i) : Measurable (f i):=(C.generatorCoefficientVector_measurable H i).comp
    (measurable_const.prodMk measurable_id)
  have hr (j : Fin 6) : Integrable (fun z=>C.timeGaussianDensityJet ε j (t,z)) volume := by
    have hh:=(hb (C.law t) A hlo (fun _=>1) measurable_const (integrable_const 1) j).1
    rwa [spatialGaussianLawWeight_jet _ A hA _ measurable_const (integrable_const 1) j] at hh
  have hj (i : Fin 4) (j : Fin 6) : Integrable (fun z=>C.timeGaussianFluxJet ε i j (t,z)) volume := by
    have hh:=(hb (C.law t) A hlo (f i) (hfm i) (hf i) j).1
    rwa [spatialGaussianLawWeight_jet _ A hA _ (hfm i) (hf i) j] at hh
  have hiρ : Integrable (fun z=>C.timeGaussianDensity ε (t,z)) volume:=
    (C.timeGaussianDensity_integrable_mass ε hε t ht.1).1
  have hiF (i : Fin 4) : Integrable (fun z=>C.timeGaussianFluxVector ε i (t,z)) volume:=
    (spatialGaussianLawWeight_integrable_norm_le (C.law t) A hA (f i) (hf i)).1
  have htest (g : ℝ×ℝ→ℝ) (hg : Integrable g volume) (j : Fin 6) :
      Integrable (fun z=>spatialTestJet φ j z*g z) volume := by
    obtain ⟨Q,hQ⟩:=(spatialTestJet_smooth φ hφ j).continuous.bounded_above_of_compact_support
      (spatialTestJet_compact φ hc j)
    exact hg.bdd_mul (spatialTestJet_smooth φ hφ j).continuous.aestronglyMeasurable (ae_of_all _ hQ)
  have pr (j : Fin 6) : (∫z,φ z*C.timeGaussianDensityJet ε j (t,z))=
      spatialJetAdjointSign j*(∫z,spatialTestJet φ j z*C.timeGaussianDensity ε (t,z)):=
    spatialGaussianLawWeight_jet_pairing (C.law t) A hA (fun _=>1) measurable_const (integrable_const 1) φ hφ hc j
  have pj (i : Fin 4) (j : Fin 6) : (∫z,φ z*C.timeGaussianFluxJet ε i j (t,z))=
      spatialJetAdjointSign j*(∫z,spatialTestJet φ j z*C.timeGaussianFluxVector ε i (t,z)):=
    spatialGaussianLawWeight_jet_pairing (C.law t) A hA (f i) (hfm i) (hf i) φ hφ hc j
  let U : Fin 7→ℝ×ℝ→ℝ:=![fun z=>C.timeGaussianDensityJet ε 3 (t,z),
    fun z=>C.timeGaussianDensityJet ε 5 (t,z),fun z=>C.timeGaussianFluxJet ε 0 3 (t,z),
    fun z=>C.timeGaussianFluxJet ε 0 1 (t,z),fun z=>C.timeGaussianFluxJet ε 1 4 (t,z),
    fun z=>C.timeGaussianFluxJet ε 2 5 (t,z),fun z=>C.timeGaussianFluxJet ε 3 2 (t,z)]
  let c : Fin 7→ℝ:=![ε/2,ε/2,1/2,1/2,1,1/2,-1]
  let V : Fin 7→ℝ×ℝ→ℝ:=![fun z=>spatialTestJet φ 3 z*C.timeGaussianDensity ε (t,z),
    fun z=>spatialTestJet φ 5 z*C.timeGaussianDensity ε (t,z),
    fun z=>spatialTestJet φ 3 z*C.timeGaussianFluxVector ε 0 (t,z),
    fun z=> -(spatialTestJet φ 1 z*C.timeGaussianFluxVector ε 0 (t,z)),
    fun z=>spatialTestJet φ 4 z*C.timeGaussianFluxVector ε 1 (t,z),
    fun z=>spatialTestJet φ 5 z*C.timeGaussianFluxVector ε 2 (t,z),
    fun z=> -(spatialTestJet φ 2 z*C.timeGaussianFluxVector ε 3 (t,z))]
  have hU (i : Fin 7) : Integrable (fun z=>φ z*U i z) volume := by
    apply Integrable.bdd_mul _ hφ.continuous.aestronglyMeasurable (ae_of_all _ hP)
    fin_cases i
    · exact hr 3
    · exact hr 5
    · exact hj 0 3
    · exact hj 0 1
    · exact hj 1 4
    · exact hj 2 5
    · exact hj 3 2
  have hV (i : Fin 7) : Integrable (V i) volume := by
    fin_cases i
    · exact htest _ hiρ 3
    · exact htest _ hiρ 5
    · exact htest _ (hiF 0) 3
    · exact (htest _ (hiF 0) 1).neg
    · exact htest _ (hiF 1) 4
    · exact htest _ (hiF 2) 5
    · exact (htest _ (hiF 3) 2).neg
  have hp (i : Fin 7) : (∫z,φ z*U i z)=∫z,V i z := by
    fin_cases i
    · simpa [U,V,spatialJetAdjointSign] using pr 3
    · simpa [U,V,spatialJetAdjointSign] using pr 5
    · simpa [U,V,spatialJetAdjointSign] using pj 0 3
    · simpa [U,V,spatialJetAdjointSign,integral_neg] using pj 0 1
    · simpa [U,V,spatialJetAdjointSign] using pj 1 4
    · simpa [U,V,spatialJetAdjointSign] using pj 2 5
    · simpa [U,V,spatialJetAdjointSign,integral_neg] using pj 3 2
  have hleft : (fun z=>φ z*C.timeGaussianStrongSource ε (t,z))=
      fun z=>∑i : Fin 7,c i*(φ z*U i z) := by
    funext z
    simp [timeGaussianStrongSource,c,U,Fin.sum_univ_succ]
    <;> ring
  have hright : (fun z=>∑i : Fin 7,c i*V i z)=
      fun z=>C.timeGaussianHeatPairing ε φ (t,z)+C.timeGaussianFluxPairing ε φ (t,z) := by
    funext z
    simp [c,V,Fin.sum_univ_succ,timeGaussianHeatPairing,timeGaussianFluxPairing,spatialGeneratorJet,spatialTestJet]
    <;> ring
  have hheat : Integrable (fun z=>C.timeGaussianHeatPairing ε φ (t,z)) volume := by
    have hh:=((htest _ hiρ 3).add (htest _ hiρ 5)).const_mul (ε/2)
    convert hh using 1
    ext z
    change (ε/2*(partialX (partialX φ) z+partialY (partialY φ) z))*_=_
    change (ε/2*(partialX (partialX φ) z+partialY (partialY φ) z))*
      C.timeGaussianDensity ε (t,z) = ε/2*(partialX (partialX φ) z*
        C.timeGaussianDensity ε (t,z)+partialY (partialY φ) z*C.timeGaussianDensity ε (t,z))
    ring
  have hflux : Integrable (fun z=>C.timeGaussianFluxPairing ε φ (t,z)) volume := by
    apply integrable_finsetSum
    intro i _
    fin_cases i
    · convert ((htest _ (hiF 0) 3).sub (htest _ (hiF 0) 1)).div_const 2 using 1
      ext z
      change ((partialX (partialX φ) z-partialX φ z)/2)*C.timeGaussianFluxVector ε 0 (t,z)=
        (partialX (partialX φ) z*C.timeGaussianFluxVector ε 0 (t,z)-
          partialX φ z*C.timeGaussianFluxVector ε 0 (t,z))/2
      ring
    · exact htest _ (hiF 1) 4
    · convert (htest _ (hiF 2) 5).div_const 2 using 1
      ext z
      change (partialY (partialY φ) z/2)*C.timeGaussianFluxVector ε 2 (t,z)=
        (partialY (partialY φ) z*C.timeGaussianFluxVector ε 2 (t,z))/2
      ring
    · exact htest _ (hiF 3) 2
  rw [hleft,integral_finsetSum _ (fun i _=>(hU i).const_mul (c i))]
  simp_rw [integral_const_mul,hp]
  have hvint (i : Fin 7) : c i*(∫z,V i z)=∫z,c i*V i z := (integral_const_mul _ _).symm
  simp_rw [hvint]
  rw [←integral_finsetSum _ (fun i _=>(hV i).const_mul (c i)),hright,integral_add hheat hflux]

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
