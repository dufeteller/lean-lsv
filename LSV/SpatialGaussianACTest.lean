import LSV.SpatialGaussianTestTimeDerivative
import LSV.SpatialACFluxTestFromDerivatives
import LSV.SpatialGaussianVariableSmoothing

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

def spatialGaussianTimeTest (ε : ℝ) (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  spatialGaussianTest (ε*(1+w.1)) φ w.2

def spatialGaussianTimeRate (ε : ℝ) (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  spatialKernelTest (fun y=>ε*spatialGaussianVarianceRate (ε*(1+w.1)) y) φ w.2

theorem spatialGaussianTimeTest_jet (ε : ℝ) (φ : ℝ×ℝ→ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) (i : Fin 6) :
    spatialTestJet (fun z=>spatialGaussianTimeTest ε φ (t,z)) i=
      fun z=>spatialGaussianTimeTest ε (spatialTestJet φ i) (t,z) :=
  spatialKernelTest_jet (spatialGaussianKernel (ε*(1+t))) φ
    (spatialGaussianKernel_continuous (ε*(1+t))).locallyIntegrable hφ hc i

theorem spatialGaussianTimeRate_jet (ε : ℝ) (φ : ℝ×ℝ→ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) (i : Fin 6) :
    spatialTestJet (fun z=>spatialGaussianTimeRate ε φ (t,z)) i=
      fun z=>spatialGaussianTimeRate ε (spatialTestJet φ i) (t,z) :=
  spatialKernelTest_jet (fun y=>ε*spatialGaussianVarianceRate (ε*(1+t)) y) φ
    ((spatialGaussianVarianceRate_continuous (ε*(1+t))).const_mul ε).locallyIntegrable hφ hc i

theorem spatialGaussianTimeTest_measurable (ε : ℝ) (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ) :
    Measurable (spatialGaussianTimeTest ε φ) :=
  spatialKernelTest_parameter_measurable _
    (spatialGaussianKernel_joint_measurable.comp
      ((measurable_const.mul (measurable_const.add measurable_fst)).prodMk measurable_snd)) φ hφ

theorem spatialGaussianTimeRate_measurable (ε : ℝ) (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ) :
    Measurable (spatialGaussianTimeRate ε φ) :=
  spatialKernelTest_parameter_measurable _
    ((spatialGaussianVarianceRate_measurable.comp
      ((measurable_const.mul (measurable_const.add measurable_fst)).prodMk measurable_snd)).const_mul ε) φ hφ

/-- The six real spatial jets have the proved temporal derivatives. -/
theorem spatialGaussianTimeTest_jet_hasDerivAt (ε : ℝ) (hε : 0<ε)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (t : ℝ) (ht : 0≤t) (i : Fin 6) (z : ℝ×ℝ) :
    HasDerivAt (fun s=>spatialTestJet (fun w=>spatialGaussianTimeTest ε φ (s,w)) i z)
      (spatialTestJet (fun w=>spatialGaussianTimeRate ε φ (t,w)) i z) t := by
  simp_rw [spatialGaussianTimeTest_jet ε φ hφ hc,spatialGaussianTimeRate_jet ε φ hφ hc]
  have hs:=(spatialTestJet_smooth φ hφ i).continuous
  have hi : Integrable (spatialTestJet φ i) volume:=
    hs.integrable_of_hasCompactSupport (spatialTestJet_compact φ hc i)
  have hd:=(spatialGaussianTest_hasDerivAt_variance (ε*(1+t)) (by positivity)
    (spatialTestJet φ i) hs hi z).comp t (((hasDerivAt_id t).const_add 1).const_mul ε)
  convert hd using 1
  · rfl
  · change (∫y,(ε*spatialGaussianVarianceRate (ε*(1+t)) y)*spatialTestJet φ i (z-y))=
      spatialKernelTest (spatialGaussianVarianceRate (ε*(1+t))) (spatialTestJet φ i) z*(ε*1)
    simp_rw [mul_assoc]
    rw [integral_const_mul,mul_one,mul_comm]
    rfl

/-- A common bound for the test and its rate uses only L¹ norms of the
compact test's true jets and uniform Gaussian kernel bounds. -/
theorem spatialGaussianTimeTest_jet_bounds (R ε : ℝ) (hε : 0<ε)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ,0≤B ∧ ∀t∈Icc 0 R,∀i z,
      |spatialTestJet (fun w=>spatialGaussianTimeTest ε φ (t,w)) i z|≤B ∧
      |spatialTestJet (fun w=>spatialGaussianTimeRate ε φ (t,w)) i z|≤B := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianKernel_variance_uniform_bound ε (ε*(1+max R 0)) hε
  let N : Fin 6→ℝ:=fun i=>∫y,‖spatialTestJet φ i y‖
  have hn (i : Fin 6) : 0≤N i:=integral_nonneg (fun _=>norm_nonneg _)
  let S:=∑ i : Fin 6,N i
  have hS : 0≤S:=Finset.sum_nonneg (fun i _=>hn i)
  have hNi (i : Fin 6) : N i≤S:=Finset.single_le_sum (fun j _=>hn j) (Finset.mem_univ i)
  refine ⟨(1+ε)*B*S,by positivity,?_⟩
  intro t ht i z
  have hAi : ε*(1+t)∈Icc ε (ε*(1+max R 0)):=by
    constructor
    · nlinarith [ht.1]
    · exact mul_le_mul_of_nonneg_left (by linarith [ht.2,le_max_left R 0]) hε.le
  have hi : Integrable (spatialTestJet φ i) volume:=
    (spatialTestJet_smooth φ hφ i).continuous.integrable_of_hasCompactSupport
    (spatialTestJet_compact φ hc i)
  rw [spatialGaussianTimeTest_jet ε φ hφ hc,spatialGaussianTimeRate_jet ε φ hφ hc]
  have htest:=spatialKernelTest_bound (spatialGaussianKernel (ε*(1+t))) _ hi B
    (fun y=>(hb _ hAi y).1) z
  have hrate:=spatialKernelTest_bound (fun y=>ε*spatialGaussianVarianceRate (ε*(1+t)) y) _ hi (ε*B)
    (fun y=>by
      rw [norm_mul,Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left (hb _ hAi y).2 hε.le) z
  have htS : B*N i≤B*S:=mul_le_mul_of_nonneg_left (hNi i) hB
  have hrS : (ε*B)*N i≤(ε*B)*S:=mul_le_mul_of_nonneg_left (hNi i) (mul_nonneg hε.le hB)
  constructor
  · exact htest.trans (htS.trans (by nlinarith [mul_nonneg hε.le (mul_nonneg hB hS)]))
  · exact hrate.trans (hrS.trans (by nlinarith [mul_nonneg hB hS]))

/-- The concrete Gaussian time test with every required regularity,
bound, measurability and temporal primitive proved from φ∈C∞c. -/
def spatialGaussianACTest (R ε : ℝ) (hε : 0<ε)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : SpatialACFluxTest R := by
  let h:=spatialGaussianTimeTest_jet_bounds R ε hε φ hφ hc
  let B:=Classical.choose h
  have hB : 0≤B:=(Classical.choose_spec h).1
  have hb:=(Classical.choose_spec h).2
  exact SpatialACFluxTest.ofDerivatives R (spatialGaussianTimeTest ε φ) (spatialGaussianTimeRate ε φ)
    (fun t _=>spatialKernelTest_smooth (spatialGaussianKernel (ε*(1+t))) φ
      (spatialGaussianKernel_continuous (ε*(1+t))).locallyIntegrable hφ hc)
    (fun t _=>spatialKernelTest_smooth (fun y=>ε*spatialGaussianVarianceRate (ε*(1+t)) y) φ
      ((spatialGaussianVarianceRate_continuous (ε*(1+t))).const_mul ε).locallyIntegrable hφ hc)
    (fun i=>by
      simp_rw [spatialGaussianTimeTest_jet ε φ hφ hc]
      exact spatialGaussianTimeTest_measurable ε _ (spatialTestJet_smooth φ hφ i).continuous.measurable)
    (fun i=>by
      simp_rw [spatialGaussianTimeRate_jet ε φ hφ hc]
      exact spatialGaussianTimeRate_measurable ε _ (spatialTestJet_smooth φ hφ i).continuous.measurable)
    B hB (fun t ht i z=>(hb t ht i z).1) (fun t ht i z=>(hb t ht i z).2)
    (fun t ht i z=>spatialGaussianTimeTest_jet_hasDerivAt ε hε φ hφ hc t ht.1 i z)

end
end LSV
