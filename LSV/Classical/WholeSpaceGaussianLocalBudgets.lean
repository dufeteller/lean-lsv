import LSV.Classical.WholeSpaceGaussianSpatialC1
import LSV.SpatialGaussianQuotientBounds
import LSV.Classical.WholeSpaceGaussianFluxL1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The denominator is bounded below locally in space UNIFORMLY over the
whole time interval. This follows from narrow continuity and compactness
of its image, with no position moment. -/
theorem timeGaussianDensity_uniform_compact_lower (ε : ℝ) (hε : 0<ε)
    (S : Set (ℝ×ℝ)) (hS : IsCompact S) :
    ∃c : ℝ,0<c ∧ ∀t∈Icc 0 d.T,∀z∈S,c≤C.timeGaussianDensity ε (t,z) := by
  obtain ⟨c,hc,hb⟩:=spatialGaussianLawDensity_uniform_compact_lower
    (C.law '' Icc 0 d.T) (isCompact_Icc.image C.continuous)
    ε (ε*(1+d.T)) hε S hS
  refine ⟨c,hc,?_⟩
  intro t ht z hz
  exact hb (C.law t) ⟨t,ht,rfl⟩ (ε*(1+t)) ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩ z hz

def coefficientLawNorm (f : ℝ×(ℝ×ℝ)→ℝ) (t : ℝ) : ℝ :=
  ∫z,‖f (t,z)‖ ∂(C.law t : Measure (ℝ×ℝ))

theorem coefficientLawNorm_measurable (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f) :
    Measurable (C.coefficientLawNorm f) :=
  (hf.norm.stronglyMeasurable.integral_kernel_prod_right'
    (κ:=narrowContinuousKernel C.law C.continuous)).measurable

theorem coefficientLawNorm_nonnegative (f : ℝ×(ℝ×ℝ)→ℝ) (t : ℝ) :
    0≤C.coefficientLawNorm f t:=integral_nonneg (fun _=>norm_nonneg _)

theorem coefficientLawNorm_integrable (f : ℝ×(ℝ×ℝ)→ℝ)
    (hi : Integrable f ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel C.law C.continuous)) :
    Integrable (C.coefficientLawNorm f) (compactTimeMeasure d.T) :=
  hi.integral_norm_compProd

/-- Values and gradients of the real averaged coefficient have a single
local bound, independent of time, times the coefficient's occupation
slice L¹ norm. The latter is proved integrable, not assumed bounded. -/
theorem timeGaussianCoefficient_local_C1_budget (ε : ℝ) (hε : 0<ε)
    (S : Set (ℝ×ℝ)) (hS : IsCompact S)
    (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f)
    (hi : Integrable f ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel C.law C.continuous)) :
    Integrable (C.coefficientLawNorm f) (compactTimeMeasure d.T) ∧
    ∃B : ℝ,0≤B ∧ ∀ᵐt ∂compactTimeMeasure d.T,∀z∈S,
      ‖C.timeGaussianCoefficient ε f (t,z)‖≤B*C.coefficientLawNorm f t ∧
      ‖fderiv ℝ (fun y=>C.timeGaussianCoefficient ε f (t,y)) z‖≤B*C.coefficientLawNorm f t := by
  obtain ⟨c,hc,hcb⟩:=C.timeGaussianDensity_uniform_compact_lower ε hε S hS
  obtain ⟨B,hB,hb⟩:=spatialGaussianConditionalWeight_C1_bound ε (ε*(1+d.T)) hε
  refine ⟨C.coefficientLawNorm_integrable f hi,B^2/c^2+B/c,by positivity,?_⟩
  filter_upwards [hi.ae_of_compProd,ae_restrict_mem measurableSet_Icc] with t hit ht
  intro z hz
  have hvar : ε*(1+t)∈Icc ε (ε*(1+d.T)):=⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
  have hh:=hb (C.law t) (ε*(1+t)) hvar (fun y=>f (t,y))
    (hf.comp (measurable_const.prodMk measurable_id)) hit c hc z (hcb t ht z hz)
  refine ⟨hh.1.trans ?_,hh.2⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (div_nonneg (sq_nonneg B) (sq_nonneg c)))
    (C.coefficientLawNorm_nonnegative f t)

/-- A common integrable temporal budget for ALL FOUR original coefficients
of the constructed regularisation. Every coefficient, density denominator,
and occupation estimate is supplied by the same original LSV curve. -/
theorem timeGaussianCoefficients_common_local_budget (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (S : Set (ℝ×ℝ)) (hS : IsCompact S) :
    ∃B : ℝ,0≤B ∧ ∃m : ℝ→ℝ,Measurable m ∧ (∀t,0≤m t) ∧
      Integrable m (compactTimeMeasure d.T) ∧
      ∀ᵐt ∂compactTimeMeasure d.T,∀i : Fin 4,∀z∈S,
        ‖C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,z)‖≤B*m t ∧
        ‖fderiv ℝ (fun y=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) z‖≤B*m t := by
  have h (i : Fin 4):=C.timeGaussianCoefficient_local_C1_budget ε hε S hS
    (C.generatorCoefficientVector i) (C.generatorCoefficientVector_measurable H i)
    (C.generatorCoefficientVector_integrable_occupation H i)
  choose B hB hb using (fun i=>(h i).2)
  let m : ℝ→ℝ:=fun t=>∑i : Fin 4,C.coefficientLawNorm (C.generatorCoefficientVector i) t
  have hm0 (t : ℝ) : 0≤m t:=Finset.sum_nonneg (fun i _=>C.coefficientLawNorm_nonnegative _ t)
  have hmn (i : Fin 4) (t : ℝ) : C.coefficientLawNorm (C.generatorCoefficientVector i) t≤m t:=
    Finset.single_le_sum (fun j _=>C.coefficientLawNorm_nonnegative _ t) (Finset.mem_univ i)
  have hBn (i : Fin 4) : B i≤∑j : Fin 4,B j:=
    Finset.single_le_sum (fun j _=>hB j) (Finset.mem_univ i)
  refine ⟨∑i : Fin 4,B i,Finset.sum_nonneg (fun i _=>hB i),m,?_,hm0,?_,?_⟩
  · exact Finset.measurable_sum _ (fun i _=>C.coefficientLawNorm_measurable _
      (C.generatorCoefficientVector_measurable H i))
  · exact integrable_finsetSum Finset.univ (fun i _=>(h i).1)
  · have ha : ∀ᵐt ∂compactTimeMeasure d.T,∀i : Fin 4,∀z∈S,
        ‖C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,z)‖≤
          B i*C.coefficientLawNorm (C.generatorCoefficientVector i) t ∧
        ‖fderiv ℝ (fun y=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) z‖≤
          B i*C.coefficientLawNorm (C.generatorCoefficientVector i) t:=
      Filter.eventually_all.mpr hb
    filter_upwards [ha] with t ht
    intro i z hz
    have hh:=mul_le_mul (hBn i) (hmn i t) (C.coefficientLawNorm_nonnegative _ t)
      (Finset.sum_nonneg (fun j _=>hB j))
    exact ⟨(ht i z hz).1.trans hh,(ht i z hz).2.trans hh⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
