import LSV.SpatialQuotientJets
import LSV.Classical.WholeSpaceGaussianAdjointSource
import LSV.Classical.WholeSpaceGaussianLocalC2Budgets
import LSV.Classical.WholeSpaceGaussianWeightedFreeze

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- Value, gradient and Hessian-row bounds control every actual spatial jet. -/
theorem spatialTestJet_norm_le_of_rows (f : ℝ×ℝ→ℝ) (z : ℝ×ℝ) (B : ℝ)
    (h0 : ‖f z‖≤B) (h1 : ‖fderiv ℝ f z‖≤B)
    (hx : ‖fderiv ℝ (partialX f) z‖≤B) (hy : ‖fderiv ℝ (partialY f) z‖≤B)
    (i : Fin 6) : ‖spatialTestJet f i z‖≤B := by
  have hb (L : (ℝ×ℝ)→L[ℝ]ℝ) (hL : ‖L‖≤B) : ‖L (1,0)‖≤B ∧ ‖L (0,1)‖≤B := by
    constructor
    · have hh:=L.le_opNorm (1,0)
      exact (by simpa using hh : ‖L (1,0)‖≤‖L‖).trans hL
    · have hh:=L.le_opNorm (0,1)
      exact (by simpa using hh : ‖L (0,1)‖≤‖L‖).trans hL
  fin_cases i
  · exact h0
  · exact (hb _ h1).1
  · exact (hb _ h1).2
  · exact (hb _ hx).1
  · exact (hb _ hx).2
  · exact (hb _ hy).2

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Explicit Borel representatives of all six jets of the four genuine
conditional Gaussian coefficient averages. -/
def timeGaussianAveragedJet (ε : ℝ) (i : Fin 4) (j : Fin 6) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  spatialQuotientJet (fun k=>C.timeGaussianFluxJet ε i k w)
    (fun k=>C.timeGaussianDensityJet ε k w) j

theorem timeGaussianAveragedJet_measurable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (i : Fin 4) (j : Fin 6) : Measurable (C.timeGaussianAveragedJet ε i j) :=
  spatialQuotientJet_measurable _ _ (C.timeGaussianFluxJet_measurable H ε i)
    (C.timeGaussianDensityJet_measurable ε) j

/-- The Borel representatives are the actual spatial derivatives on one
common full-measure set of times, at every spatial point. -/
theorem timeGaussianAveragedJet_actual (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐt∂compactTimeMeasure d.T,∀i : Fin 4,∀j : Fin 6,∀z,
      C.timeGaussianAveragedJet ε i j (t,z)=
        spatialTestJet (fun y=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) j z := by
  filter_upwards [C.generatorCoefficientVector_integrable_slices H,
    C.timeGaussianFluxJet_actual H ε hε,ae_restrict_mem measurableSet_Icc] with t hi hj ht
  intro i j z
  have hA : 0<ε*(1+t):=mul_pos hε (by linarith [ht.1])
  have hf:=spatialGaussianLawWeight_contDiff_two (C.law t) (ε*(1+t)) hA
    (fun y=>C.generatorCoefficientVector i (t,y))
    ((C.generatorCoefficientVector_measurable H i).comp (measurable_const.prodMk measurable_id)) (hi i)
  have hg:=C.timeGaussianDensity_contDiff_two ε hε t ht.1
  have hn:=fun y=>(C.timeGaussianDensity_positive ε hε (t,y) ht.1).ne'
  have he:=spatialTestJet_quotient (fun y=>C.timeGaussianFluxVector ε i (t,y))
    (fun y=>C.timeGaussianDensity ε (t,y)) hf hg hn j z
  simp_rw [hj i,C.timeGaussianDensityJet_actual ε hε t ht.1] at he
  exact he.symm

/-- Adjoint coefficients in the order p, px, py, pxx, pxy, pyy.
The added heat covariance contributes only to coefficients three and five. -/
def timeGaussianAdjointJetCoefficients (ε : ℝ) : Fin 6→ℝ×(ℝ×ℝ)→ℝ :=
  ![fun w=>C.timeGaussianAveragedJet ε 0 1 w/2-C.timeGaussianAveragedJet ε 3 2 w+
      C.timeGaussianAveragedJet ε 0 3 w/2+C.timeGaussianAveragedJet ε 1 4 w+
      C.timeGaussianAveragedJet ε 2 5 w/2,
    fun w=>C.timeGaussianAveragedJet ε 0 0 w/2+C.timeGaussianAveragedJet ε 0 1 w+
      C.timeGaussianAveragedJet ε 1 2 w,
    fun w=> -C.timeGaussianAveragedJet ε 3 0 w+C.timeGaussianAveragedJet ε 1 1 w+
      C.timeGaussianAveragedJet ε 2 2 w,
    fun w=>(C.timeGaussianAveragedJet ε 0 0 w+ε)/2,
    C.timeGaussianAveragedJet ε 1 0,
    fun w=>(C.timeGaussianAveragedJet ε 2 0 w+ε)/2]

theorem timeGaussianAdjointJetCoefficients_measurable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (i : Fin 6) : Measurable (C.timeGaussianAdjointJetCoefficients ε i) := by
  have hq:=C.timeGaussianAveragedJet_measurable H ε
  fin_cases i
  · exact (((((hq 0 1).div_const 2).sub (hq 3 2)).add ((hq 0 3).div_const 2)).add (hq 1 4)).add ((hq 2 5).div_const 2)
  · exact (((hq 0 0).div_const 2).add (hq 0 1)).add (hq 1 2)
  · exact ((hq 3 0).neg.add (hq 1 1)).add (hq 2 2)
  · exact ((hq 0 0).add_const ε).div_const 2
  · exact hq 1 0
  · exact ((hq 2 0).add_const ε).div_const 2

/-- These Borel formulas coincide with the six actual adjoint coefficients,
including the unchanged price drift and the added heat covariance. -/
theorem timeGaussianAdjointJetCoefficients_actual (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐt∂compactTimeMeasure d.T,∀i : Fin 6,∀z,
      C.timeGaussianAdjointJetCoefficients ε i (t,z)=
        spatialAdjointJetCoefficients
          (fun j y=>C.timeGaussianDrift ε j (t,y))
          (fun j y=>C.timeGaussianCovariance ε j (t,y)) i z := by
  filter_upwards [C.generatorCoefficientVector_integrable_slices H,
    C.timeGaussianAveragedJet_actual H ε hε,ae_restrict_mem measurableSet_Icc]
    with t hi hj ht
  let f : Fin 4→ℝ×ℝ→ℝ:=fun k y=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector k) (t,y)
  have hf (k : Fin 4) : ContDiff ℝ 2 (f k):=
    C.timeGaussianCoefficient_contDiff_two ε hε _
      (C.generatorCoefficientVector_measurable H k) t ht.1 (hi k)
  have hconst (j : Fin 6) (z : ℝ×ℝ) : spatialTestJet (fun _ : ℝ×ℝ=>ε) j z=
      if j=0 then ε else 0 := by
    have hx : partialX (fun _ : ℝ×ℝ=>ε)=fun _=>0 := by
      funext y
      simp [partialX]
    have hy : partialY (fun _ : ℝ×ℝ=>ε)=fun _=>0 := by
      funext y
      simp [partialY]
    fin_cases j <;> simp [spatialTestJet,hx,hy,partialX,partialY]
  have hq (k : Fin 4) (j : Fin 6) (z : ℝ×ℝ) :
      C.timeGaussianAveragedJet ε k j (t,z)=spatialTestJet (f k) j z:=hj k j z
  have hneg : (fun y=>C.timeGaussianDrift ε 0 (t,y))=fun y=>(-1/2:ℝ)*f 0 y := by
    funext y
    change -f 0 y/2=(-1/2:ℝ)*f 0 y
    ring
  have hn (j : Fin 6) (z : ℝ×ℝ) :
      spatialTestJet (fun y=>C.timeGaussianDrift ε 0 (t,y)) j z=
        (-1/2:ℝ)*spatialTestJet (f 0) j z := by
    rw [hneg,spatialTestJet_c2_const_mul (-1/2) (f 0) (hf 0)]
  have ha (k : Fin 4) (j : Fin 6) (z : ℝ×ℝ) :
      spatialTestJet (fun y=>f k y+ε) j z=
        spatialTestJet (f k) j z+(if j=0 then ε else 0) := by
    rw [spatialTestJet_c2_add (f k) (fun _=>ε) (hf k) contDiff_const,hconst]
  intro i z
  fin_cases i
  · change C.timeGaussianAveragedJet ε 0 1 (t,z)/2-C.timeGaussianAveragedJet ε 3 2 (t,z)+
      C.timeGaussianAveragedJet ε 0 3 (t,z)/2+C.timeGaussianAveragedJet ε 1 4 (t,z)+
      C.timeGaussianAveragedJet ε 2 5 (t,z)/2=
      -spatialTestJet (fun y=>C.timeGaussianDrift ε 0 (t,y)) 1 z-spatialTestJet (f 3) 2 z+
        spatialTestJet (fun y=>f 0 y+ε) 3 z/2+spatialTestJet (f 1) 4 z+
        spatialTestJet (fun y=>f 2 y+ε) 5 z/2
    rw [hq 0 1,hq 3 2,hq 0 3,hq 1 4,hq 2 5,hn,ha,ha]
    norm_num
    <;> ring
  · change C.timeGaussianAveragedJet ε 0 0 (t,z)/2+C.timeGaussianAveragedJet ε 0 1 (t,z)+
      C.timeGaussianAveragedJet ε 1 2 (t,z)=
      -spatialTestJet (fun y=>C.timeGaussianDrift ε 0 (t,y)) 0 z+
        spatialTestJet (fun y=>f 0 y+ε) 1 z+spatialTestJet (f 1) 2 z
    rw [hq 0 0,hq 0 1,hq 1 2,hn,ha]
    norm_num
    <;> ring
  · change -C.timeGaussianAveragedJet ε 3 0 (t,z)+C.timeGaussianAveragedJet ε 1 1 (t,z)+
      C.timeGaussianAveragedJet ε 2 2 (t,z)=
      -spatialTestJet (f 3) 0 z+spatialTestJet (f 1) 1 z+spatialTestJet (fun y=>f 2 y+ε) 2 z
    rw [hq 3 0,hq 1 1,hq 2 2,ha]
    norm_num
  · change (C.timeGaussianAveragedJet ε 0 0 (t,z)+ε)/2=(spatialTestJet (f 0) 0 z+ε)/2
    rw [hq]
  · exact hq 1 0 z
  · change (C.timeGaussianAveragedJet ε 2 0 (t,z)+ε)/2=(spatialTestJet (f 2) 0 z+ε)/2
    rw [hq]

/-- The actual strong time source is represented by the explicit Borel
adjoint multipliers and the same six genuine density jets. -/
theorem timeGaussianStrongSource_eq_borel_adjoint_sum (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐt∂compactTimeMeasure d.T,∀z,
      C.timeGaussianStrongSource ε (t,z)=
        ∑i : Fin 6,C.timeGaussianAdjointJetCoefficients ε i (t,z)*C.timeGaussianDensityJet ε i (t,z) := by
  filter_upwards [C.timeGaussianStrongSource_eq_adjoint_jet_sum H ε hε,
    C.timeGaussianAdjointJetCoefficients_actual H ε hε,ae_restrict_mem measurableSet_Icc]
    with t hs hc ht
  intro z
  rw [hs z]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc i z]
  exact congrArg (_*·) (congrFun (C.timeGaussianDensityJet_actual ε hε t ht.1 i) z)

/-- Uniform local bounds for the explicit Borel jet representatives,
derived from the already proved actual local C2 bounds. -/
theorem timeGaussianAveragedJet_uniform_local_bound (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (S : Set (ℝ×ℝ)) (hS : IsCompact S) :
    ∃B : ℝ,0≤B ∧ ∀ᵐt∂compactTimeMeasure d.T,∀i : Fin 4,∀j : Fin 6,∀z∈S,
      |C.timeGaussianAveragedJet ε i j (t,z)|≤B := by
  obtain ⟨B,hB,hb⟩:=C.timeGaussianCoefficients_uniform_local_C2_budget H hlampos hi₀ ε hε S hS
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,C.timeGaussianAveragedJet_actual H ε hε] with t ht ha
  intro i j z hz
  rw [ha i j z]
  simpa only [Real.norm_eq_abs] using spatialTestJet_norm_le_of_rows
    (fun y=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) z B
    (ht i z hz).1 (ht i z hz).2.1 (ht i z hz).2.2.1 (ht i z hz).2.2.2 j

/-- All six adjoint multipliers have a common local time-uniform bound.
Only the original G0 factor moment is used. -/
theorem timeGaussianAdjointJetCoefficients_uniform_local_bound (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (S : Set (ℝ×ℝ)) (hS : IsCompact S) :
    ∃B : ℝ,0≤B ∧ ∀ᵐt∂compactTimeMeasure d.T,∀i : Fin 6,∀z∈S,
      |C.timeGaussianAdjointJetCoefficients ε i (t,z)|≤B := by
  obtain ⟨B,hB,hb⟩:=C.timeGaussianAveragedJet_uniform_local_bound H hlampos hi₀ ε hε S hS
  refine ⟨6*(B+ε+1),by positivity,?_⟩
  filter_upwards [hb] with t ht
  intro i z hz
  have hq (k : Fin 4) (j : Fin 6) := abs_le.mp (ht k j z hz)
  fin_cases i
  · change |C.timeGaussianAveragedJet ε 0 1 (t,z)/2-C.timeGaussianAveragedJet ε 3 2 (t,z)+
      C.timeGaussianAveragedJet ε 0 3 (t,z)/2+C.timeGaussianAveragedJet ε 1 4 (t,z)+
      C.timeGaussianAveragedJet ε 2 5 (t,z)/2|≤_
    apply abs_le.mpr
    constructor <;> linarith [hq 0 1,hq 3 2,hq 0 3,hq 1 4,hq 2 5]
  · change |C.timeGaussianAveragedJet ε 0 0 (t,z)/2+C.timeGaussianAveragedJet ε 0 1 (t,z)+
      C.timeGaussianAveragedJet ε 1 2 (t,z)|≤_
    apply abs_le.mpr
    constructor <;> linarith [hq 0 0,hq 0 1,hq 1 2]
  · change |-C.timeGaussianAveragedJet ε 3 0 (t,z)+C.timeGaussianAveragedJet ε 1 1 (t,z)+
      C.timeGaussianAveragedJet ε 2 2 (t,z)|≤_
    apply abs_le.mpr
    constructor <;> linarith [hq 3 0,hq 1 1,hq 2 2]
  · change |(C.timeGaussianAveragedJet ε 0 0 (t,z)+ε)/2|≤_
    apply abs_le.mpr
    constructor <;> linarith [hq 0 0]
  · exact (ht 1 0 z hz).trans (by linarith)
  · change |(C.timeGaussianAveragedJet ε 2 0 (t,z)+ε)/2|≤_
    apply abs_le.mpr
    constructor <;> linarith [hq 2 0]

/-- The actual adjoint multipliers restricted to a measurable spatial set. -/
def timeGaussianRestrictedAdjoint (ε : ℝ) (S : Set (ℝ×ℝ))
    (i : Fin 6) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  S.indicator (fun z=>C.timeGaussianAdjointJetCoefficients ε i (w.1,z)) w.2

theorem timeGaussianRestrictedAdjoint_measurable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (S : Set (ℝ×ℝ)) (hS : MeasurableSet S) (i : Fin 6) :
    Measurable (C.timeGaussianRestrictedAdjoint ε S i) := by
  have he : C.timeGaussianRestrictedAdjoint ε S i=
      (Prod.snd ⁻¹' S).indicator (C.timeGaussianAdjointJetCoefficients ε i) := by
    funext w
    by_cases hw:w.2∈S <;> simp [timeGaussianRestrictedAdjoint,hw]
  rw [he]
  exact (C.timeGaussianAdjointJetCoefficients_measurable H ε i).indicator (hS.preimage measurable_snd)

/-- A concrete local freezing limit for the actual Borel adjoint
multipliers on any compact spatial set. Their budget and all product
integrability are derived, not supplied as operator assumptions. -/
theorem timeGaussianRestrictedAdjoint_freeze_tendsto (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (S : Set (ℝ×ℝ)) (hS : IsCompact S) :
    Tendsto (C.timeGaussianJetFreezeError ε (C.timeGaussianRestrictedAdjoint ε S)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩:=C.timeGaussianAdjointJetCoefficients_uniform_local_bound H hlampos hi₀ ε hε S hS
  apply C.timeGaussianJetFreezeError_tendsto ε hε (C.timeGaussianRestrictedAdjoint ε S)
    (C.timeGaussianRestrictedAdjoint_measurable H ε S hS.measurableSet) (fun _=>B) (integrable_const B)
  filter_upwards [hb] with t ht
  intro i z
  by_cases hz:z∈S
  · simpa [timeGaussianRestrictedAdjoint,hz] using ht i z hz
  · simpa [timeGaussianRestrictedAdjoint,hz] using hB

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
