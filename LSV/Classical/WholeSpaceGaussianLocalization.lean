import LSV.Classical.WholeSpaceGaussianCholesky
import LSV.SpatialCompactLocalization
import LSV.PlanarCoefficientField

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Actual compact localization of the four averaged original coefficients,
with zero extension outside the original time horizon. -/
def localizedGaussianCoefficient (ε : ℝ) (m : ℕ) (i : Fin 4)
    (w : ℝ×(ℝ×ℝ)) : ℝ :=
  if w.1∈Icc 0 d.T then spatialCompactLocalization m 0
    (fun z=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (w.1,z)) w.2 else 0

def localizedGaussianCovariance (ε : ℝ) (m : ℕ) : Fin 3→ℝ×(ℝ×ℝ)→ℝ :=
  ![fun w=>C.localizedGaussianCoefficient ε m 0 w+ε,
    C.localizedGaussianCoefficient ε m 1,
    fun w=>C.localizedGaussianCoefficient ε m 2 w+ε]

def localizedGaussianDrift (ε : ℝ) (m : ℕ) : Fin 2→ℝ×(ℝ×ℝ)→ℝ :=
  ![fun w=>-C.localizedGaussianCoefficient ε m 0 w/2,
    C.localizedGaussianCoefficient ε m 3]

theorem localizedGaussianCoefficient_measurable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (m : ℕ) (i : Fin 4) : Measurable (C.localizedGaussianCoefficient ε m i) := by
  have hχ:Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialSmoothCutoff m w.2):=
    (spatialSmoothCutoff_smooth m).continuous.measurable.comp measurable_snd
  have hf:=C.timeGaussianCoefficient_measurable ε _ (C.generatorCoefficientVector_measurable H i)
  have hh : Measurable (fun w : ℝ×(ℝ×ℝ)=> if w.1∈Icc 0 d.T then
      spatialSmoothCutoff m w.2*C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) w
      else (0:ℝ)) :=
    (hχ.mul hf).ite (measurableSet_Icc.preimage measurable_fst) measurable_const
  convert hh using 1
  ext w
  simp [localizedGaussianCoefficient,spatialCompactLocalization]

theorem localizedGaussianCovariance_measurable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (m : ℕ) (i : Fin 3) : Measurable (C.localizedGaussianCovariance ε m i) := by
  fin_cases i
  · exact (C.localizedGaussianCoefficient_measurable H ε m 0).add_const ε
  · exact C.localizedGaussianCoefficient_measurable H ε m 1
  · exact (C.localizedGaussianCoefficient_measurable H ε m 2).add_const ε

theorem localizedGaussianDrift_measurable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (m : ℕ) (i : Fin 2) : Measurable (C.localizedGaussianDrift ε m i) := by
  fin_cases i
  · exact (C.localizedGaussianCoefficient_measurable H ε m 0).neg.div_const 2
  · exact C.localizedGaussianCoefficient_measurable H ε m 3

/-- A genuine coefficient field for the time-averaged Euler construction. -/
def localizedGaussianField (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (m : ℕ) :
    PlanarCoefficientField where
  drift:=C.localizedGaussianDrift ε m
  covariance:=C.localizedGaussianCovariance ε m
  drift_measurable:=C.localizedGaussianDrift_measurable H ε m
  covariance_measurable:=C.localizedGaussianCovariance_measurable H ε m

/-- Literal requested convex interpolation of covariance, with only a
cutoff of the drift. No spurious heat drift is introduced. -/
theorem localizedGaussianCovariance_inside (ε : ℝ) (m : ℕ) (t : ℝ)
    (ht : t∈Icc 0 d.T) (z : ℝ×ℝ) (i : Fin 3) :
    C.localizedGaussianCovariance ε m i (t,z)=
      spatialSmoothCutoff m z*C.timeGaussianCovariance ε i (t,z)+
        (1-spatialSmoothCutoff m z)*(if i=1 then 0 else ε) := by
  fin_cases i <;> simp [localizedGaussianCovariance,localizedGaussianCoefficient,
    spatialCompactLocalization,timeGaussianCovariance,generatorCoefficientVector,ht,ht.1,ht.2] <;> ring

theorem localizedGaussianDrift_inside (ε : ℝ) (m : ℕ) (t : ℝ)
    (ht : t∈Icc 0 d.T) (z : ℝ×ℝ) (i : Fin 2) :
    C.localizedGaussianDrift ε m i (t,z)=
      spatialSmoothCutoff m z*C.timeGaussianDrift ε i (t,z) := by
  fin_cases i <;> simp [localizedGaussianDrift,localizedGaussianCoefficient,
    spatialCompactLocalization,timeGaussianDrift,generatorCoefficientVector,ht,ht.1,ht.2] <;> ring

theorem localizedGaussianField_outside (ε : ℝ) (m : ℕ) (t : ℝ)
    (ht : t∉Icc 0 d.T) (z : ℝ×ℝ) :
    (∀i : Fin 3,C.localizedGaussianCovariance ε m i (t,z)=(if i=1 then 0 else ε)) ∧
    (∀i : Fin 2,C.localizedGaussianDrift ε m i (t,z)=0) := by
  have ht' : ¬(0≤t ∧ t≤d.T) := ht
  constructor
  · intro i
    fin_cases i <;> simp [localizedGaussianCovariance,localizedGaussianCoefficient,ht']
  · intro i
    fin_cases i <;> simp [localizedGaussianDrift,localizedGaussianCoefficient,ht']

/-- Exact equality in the closed inner ball, at every original time. -/
theorem localizedGaussianField_eq_on_closedBall (ε : ℝ) (m : ℕ) (t : ℝ)
    (ht : t∈Icc 0 d.T) (z : ℝ×ℝ) (hz : z∈Metric.closedBall 0 ((m:ℝ)+1)) :
    (∀i : Fin 3,C.localizedGaussianCovariance ε m i (t,z)=C.timeGaussianCovariance ε i (t,z)) ∧
    (∀i : Fin 2,C.localizedGaussianDrift ε m i (t,z)=C.timeGaussianDrift ε i (t,z)) := by
  constructor
  · intro i
    rw [C.localizedGaussianCovariance_inside ε m t ht z i,spatialSmoothCutoff_one_on_closedBall m z hz]
    simp
  · intro i
    rw [C.localizedGaussianDrift_inside ε m t ht z i,spatialSmoothCutoff_one_on_closedBall m z hz,one_mul]

/-- Ellipticity survives spatial localization and the temporal extension.
The full-measure time set is with respect to Lebesgue measure on R. -/
theorem localizedGaussianCovariance_elliptic (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∀ᵐt∂(volume:Measure ℝ),∀z : ℝ×ℝ,∀u v : ℝ,
      ε*(u^2+v^2)≤C.localizedGaussianCovariance ε m 0 (t,z)*u^2+
        2*C.localizedGaussianCovariance ε m 1 (t,z)*u*v+
        C.localizedGaussianCovariance ε m 2 (t,z)*v^2 := by
  have he : ∀ᵐt∂(volume:Measure ℝ),t∈Icc 0 d.T→∀z : ℝ×ℝ,∀u v : ℝ,
      ε*(u^2+v^2)≤C.timeGaussianCovariance ε 0 (t,z)*u^2+
        2*C.timeGaussianCovariance ε 1 (t,z)*u*v+C.timeGaussianCovariance ε 2 (t,z)*v^2 :=
    (ae_restrict_iff' measurableSet_Icc).mp (C.timeGaussianCovariance_elliptic H ε hε)
  filter_upwards [he] with t ht
  intro z u v
  by_cases htT : t∈Icc 0 d.T
  · rw [C.localizedGaussianCovariance_inside ε m t htT z 0,
      C.localizedGaussianCovariance_inside ε m t htT z 1,
      C.localizedGaussianCovariance_inside ε m t htT z 2]
    norm_num only [Fin.isValue,show (0:Fin 3)≠1 by decide,show (2:Fin 3)≠1 by decide,ite_false,ite_true]
    have hh:=mul_le_mul_of_nonneg_left (ht htT z u v) (spatialSmoothCutoff_bounds m z).1
    nlinarith only [hh]
  · have hh:=(C.localizedGaussianField_outside ε m t htT z).1
    rw [hh 0,hh 1,hh 2]
    norm_num
    ring_nf
    exact le_rfl

/-- The four cut-off fields are globally bounded and globally Lipschitz,
with one constant and one full-measure time set. These estimates are
derived from the original G0 Gaussian moment, not imposed on the fields. -/
theorem localizedGaussianCoefficient_uniform_global_C1_budget (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃K : ℝ,0≤K ∧ ∀ᵐt∂(volume:Measure ℝ),∀i : Fin 4,
      ContDiff ℝ 1 (fun z=>C.localizedGaussianCoefficient ε m i (t,z)) ∧
      (∀z,‖C.localizedGaussianCoefficient ε m i (t,z)‖≤K ∧
        ‖fderiv ℝ (fun y=>C.localizedGaussianCoefficient ε m i (t,y)) z‖≤K) ∧
      LipschitzWith K.toNNReal (fun z=>C.localizedGaussianCoefficient ε m i (t,z)) := by
  obtain ⟨B,hB,hb⟩:=C.timeGaussianCoefficients_uniform_local_C1_budget H hlampos hi₀ ε hε
    (tsupport (spatialSmoothCutoff m)) (spatialSmoothCutoff_compact m)
  obtain ⟨K,hK,hk⟩:=spatialCompactLocalization_uniform_C1_budget m 0 B hB
  have hgood : ∀ᵐt∂compactTimeMeasure d.T,∀i : Fin 4,
      ContDiff ℝ 1 (fun z=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,z)) ∧
      (∀z∈tsupport (spatialSmoothCutoff m),
        ‖C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,z)‖≤B ∧
        ‖fderiv ℝ (fun y=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) z‖≤B) := by
    filter_upwards [hb,C.generatorCoefficientVector_integrable_slices H,ae_restrict_mem measurableSet_Icc]
      with t ht hi htT
    intro i
    exact ⟨C.timeGaussianCoefficient_contDiff_one ε hε _
      (C.generatorCoefficientVector_measurable H i) t htT.1 (hi i),ht i⟩
  have he:=(ae_restrict_iff' measurableSet_Icc).mp hgood
  refine ⟨K,hK,?_⟩
  filter_upwards [he] with t ht
  intro i
  by_cases htT : t∈Icc 0 d.T
  · have hf:=(ht htT i).1
    have hh:=hk _ hf (ht htT i).2
    simpa only [localizedGaussianCoefficient,htT,ite_true] using
      And.intro (spatialCompactLocalization_contDiff_one m 0 _ hf) hh
  · simp only [localizedGaussianCoefficient,htT,ite_false]
    exact ⟨contDiff_const,fun z=>by simpa using And.intro hK hK,
      (LipschitzWith.const (0:ℝ)).weaken (by positivity)⟩

private theorem scalar_affine_global_bound {f : ℝ×ℝ→ℝ} {K E : ℝ} (hK : 0≤K)
    (hf : ∀z,‖f z‖≤K) (hlip : LipschitzWith K.toNNReal f)
    (a c : ℝ) (ha : |a|≤1) (hc : |c|≤E) :
    (∀z,‖a*f z+c‖≤K+E) ∧ LipschitzWith K.toNNReal (fun z=>a*f z+c) := by
  constructor
  · intro z
    calc
      ‖a*f z+c‖≤‖a*f z‖+‖c‖:=norm_add_le _ _
      _=|a| * ‖f z‖+|c| :=by simp only [norm_mul,Real.norm_eq_abs]
      _≤1*K+E:=add_le_add (mul_le_mul ha (hf z) (norm_nonneg _) (by norm_num)) hc
      _=K+E:=by ring
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    have he : (a*f x+c)-(a*f y+c)=a*(f x-f y):=by ring
    rw [he,abs_mul]
    calc
      |a| * |f x-f y|≤1*|f x-f y|:=mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _≤(K.toNNReal:ℝ)*dist x y:=by
        simpa only [one_mul,Real.dist_eq] using hlip.dist_le_mul x y

/-- The actual localized two-dimensional coefficient field is globally
bounded and globally Lipschitz in space, on a common full-measure time
set. The constants are constructed from the original G0 hypotheses. -/
theorem localizedGaussianField_uniform_global_budget (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃B : ℝ,0≤B ∧ ∃L : NNReal,∀ᵐt∂(volume:Measure ℝ),
      (∀i : Fin 2,(∀z,‖(C.localizedGaussianField H ε m).drift i (t,z)‖≤B) ∧
        LipschitzWith L (fun z=>(C.localizedGaussianField H ε m).drift i (t,z))) ∧
      (∀i : Fin 3,(∀z,‖(C.localizedGaussianField H ε m).covariance i (t,z)‖≤B) ∧
        LipschitzWith L (fun z=>(C.localizedGaussianField H ε m).covariance i (t,z))) := by
  obtain ⟨K,hK,hk⟩:=C.localizedGaussianCoefficient_uniform_global_C1_budget H hlampos hi₀ ε hε m
  refine ⟨K+|ε|,by positivity,K.toNNReal,?_⟩
  filter_upwards [hk] with t ht
  have hh (i : Fin 4) (a c : ℝ) (ha : |a|≤1) (hc : |c|≤|ε|) :=
    scalar_affine_global_bound hK (fun z=>(ht i).2.1 z |>.1) (ht i).2.2 a c ha hc
  constructor
  · intro i
    fin_cases i
    · simpa [localizedGaussianField,localizedGaussianDrift,div_eq_mul_inv,mul_comm] using
        hh 0 (-(1/2)) 0 (by norm_num) (by simp)
    · simpa [localizedGaussianField,localizedGaussianDrift] using hh 3 1 0 (by norm_num) (by simp)
  · intro i
    fin_cases i
    · simpa [localizedGaussianField,localizedGaussianCovariance] using hh 0 1 ε (by norm_num) le_rfl
    · simpa [localizedGaussianField,localizedGaussianCovariance] using hh 1 1 0 (by norm_num) (by simp)
    · simpa [localizedGaussianField,localizedGaussianCovariance] using hh 2 1 ε (by norm_num) le_rfl

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
