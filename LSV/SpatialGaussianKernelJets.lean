import LSV.SpatialGaussianFrechetBounds
import LSV.ScalarFrozenGaussianJointMeasurable
import LSV.PeriodicTestSmoothing

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- Explicit real one-dimensional Gaussian derivatives, through order3. -/
def gaussianRealJet (A : ℝ) : Fin 4→ℝ→ℝ :=
  ![gaussianPDFReal 0 A.toNNReal,scalarGaussianFirst 0 A,
    scalarGaussianSecond 0 A,scalarGaussianThird 0 A]

theorem gaussianRealJet_contDiff (A : ℝ) (i : Fin 4) :
    ContDiff ℝ ∞ (gaussianRealJet A i) := by
  fin_cases i
  · exact scalarGaussian_contDiff 0 A
  · exact scalarGaussianFirst_contDiff 0 A
  · exact scalarGaussianSecond_contDiff 0 A
  · exact scalarGaussianThird_contDiff 0 A

theorem gaussianRealJet_hasDerivAt (A : ℝ) (hA : 0<A) (i : Fin 3) (x : ℝ) :
    HasDerivAt (gaussianRealJet A i.castSucc) (gaussianRealJet A i.succ x) x := by
  fin_cases i
  · exact scalarGaussian_hasDerivAt 0 A x hA
  · exact scalarGaussianFirst_hasDerivAt 0 A x hA
  · exact scalarGaussianSecond_hasDerivAt 0 A x hA

theorem gaussianRealJet_measurable (i : Fin 4) :
    Measurable (fun w : ℝ×ℝ=>gaussianRealJet w.1 i w.2) := by
  fin_cases i
  · change Measurable (fun w : ℝ×ℝ=>gaussianPDFReal 0 w.1.toNNReal w.2)
    fun_prop
  · change Measurable (fun w : ℝ×ℝ=>scalarGaussianFirst 0 w.1 w.2)
    unfold scalarGaussianFirst
    fun_prop
  · change Measurable (fun w : ℝ×ℝ=>scalarGaussianSecond 0 w.1 w.2)
    unfold scalarGaussianSecond
    fun_prop
  · change Measurable (fun w : ℝ×ℝ=>scalarGaussianThird 0 w.1 w.2)
    unfold scalarGaussianThird
    fun_prop

theorem gaussianRealJet_uniform_bound (lo hi : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀A∈Icc lo hi,∀i : Fin 4,∀x,‖gaussianRealJet A i x‖≤B := by
  obtain ⟨B,hB,hb⟩:=scalarGaussian_jets_uniform_bound lo hi hlo
  refine ⟨B,hB,?_⟩
  intro A hA i x
  have hh:=hb A hA 0 x
  fin_cases i
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2.1
  · exact hh.2.2.2.1

/-- Each derivative through order2 has a uniform genuine L1 budget on
positive compact variance intervals. The normalization of the enlarged
Gaussian, not a uniform pointwise constant, controls the tails. -/
theorem gaussianRealJet_uniform_L1_bound (lo : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀A : ℝ,lo≤A→∀i : Fin 3,
      Integrable (gaussianRealJet A i.castSucc) volume ∧
        (∫x,‖gaussianRealJet A i.castSucc x‖)≤B := by
  let c1:=Real.sqrt 2*scalarGaussianPolynomialConstant 1
  let c2:=Real.sqrt 2*(scalarGaussianPolynomialConstant 2+scalarGaussianPolynomialConstant 0)
  have hc1 : 0≤c1:=by dsimp [c1,scalarGaussianPolynomialConstant];positivity
  have hc2 : 0≤c2:=by dsimp [c2,scalarGaussianPolynomialConstant];positivity
  refine ⟨1+c1/Real.sqrt lo+c2/lo,by positivity,?_⟩
  intro A hA i
  have hp:0<A:=hlo.trans_le hA
  have hp2:Real.toNNReal (2*A)≠0:=by positivity
  have hg:=integrable_gaussianPDFReal 0 (Real.toNNReal (2*A))
  have hmass:=integral_gaussianPDFReal_eq_one 0 hp2
  fin_cases i
  · refine ⟨integrable_gaussianPDFReal 0 A.toNNReal,?_⟩
    change (∫x,‖gaussianPDFReal 0 A.toNNReal x‖)≤_
    simp_rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    rw [integral_gaussianPDFReal_eq_one 0 (by positivity : A.toNNReal≠0)]
    have h1 : 0≤c1/Real.sqrt lo:=by positivity
    have h2 : 0≤c2/lo:=by positivity
    linarith
  · refine ⟨scalarGaussianFirst_integrable 0 A hp,?_⟩
    have hh:=integral_mono (scalarGaussianFirst_integrable 0 A hp).norm
      (hg.const_mul (c1/Real.sqrt A)) (scalarGaussianFirst_enlargement 0 A · hp)
    rw [integral_const_mul,hmass,mul_one] at hh
    have hdiv : c1/Real.sqrt A≤c1/Real.sqrt lo :=
      div_le_div_of_nonneg_left hc1 (Real.sqrt_pos.mpr hlo) (Real.sqrt_le_sqrt hA)
    apply hh.trans (hdiv.trans _)
    have h2 : 0≤c2/lo:=by positivity
    linarith
  · refine ⟨scalarGaussianSecond_integrable 0 A hp,?_⟩
    have hh:=integral_mono (scalarGaussianSecond_integrable 0 A hp).norm
      (hg.const_mul (c2/A)) (scalarGaussianSecond_enlargement 0 A · hp)
    rw [integral_const_mul,hmass,mul_one] at hh
    have hdiv : c2/A≤c2/lo:=div_le_div_of_nonneg_left hc2 hlo hA
    apply hh.trans (hdiv.trans _)
    have h1 : 0≤c1/Real.sqrt lo:=by positivity
    linarith

/-- Tensor-product Gaussian derivative kernels. -/
def spatialGaussianTensor (A : ℝ) (i j : Fin 3) (z : ℝ×ℝ) : ℝ :=
  gaussianRealJet A i.castSucc z.1*gaussianRealJet A j.castSucc z.2

theorem spatialGaussianTensor_contDiff (A : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ (spatialGaussianTensor A i j) :=
  ((gaussianRealJet_contDiff A i.castSucc).comp contDiff_fst).mul
    ((gaussianRealJet_contDiff A j.castSucc).comp contDiff_snd)

theorem spatialGaussianTensor_measurable (i j : Fin 3) :
    Measurable (fun w : ℝ×(ℝ×ℝ)=>spatialGaussianTensor w.1 i j w.2) :=
  ((gaussianRealJet_measurable i.castSucc).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    ((gaussianRealJet_measurable j.castSucc).comp (measurable_fst.prodMk measurable_snd.snd))

theorem spatialGaussianTensor_partialX (A : ℝ) (hA : 0<A) (i j : Fin 3) (z : ℝ×ℝ) :
    partialX (spatialGaussianTensor A i j) z=
      gaussianRealJet A i.succ z.1*gaussianRealJet A j.castSucc z.2 := by
  have hd:=smooth_slice_derivative_x _ (spatialGaussianTensor_contDiff A i j) z.1 z.2
  apply hd.unique
  simpa only [spatialGaussianTensor] using
    (gaussianRealJet_hasDerivAt A hA i z.1).mul_const (gaussianRealJet A j.castSucc z.2)

theorem spatialGaussianTensor_partialY (A : ℝ) (hA : 0<A) (i j : Fin 3) (z : ℝ×ℝ) :
    partialY (spatialGaussianTensor A i j) z=
      gaussianRealJet A i.castSucc z.1*gaussianRealJet A j.succ z.2 := by
  have hd:=smooth_slice_derivative_y _ (spatialGaussianTensor_contDiff A i j) z.1 z.2
  apply hd.unique
  simpa only [spatialGaussianTensor] using
    (gaussianRealJet_hasDerivAt A hA j z.2).const_mul (gaussianRealJet A i.castSucc z.1)

theorem spatialGaussianTensor_uniform_C1_bound (lo hi : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀A∈Icc lo hi,∀i j : Fin 3,∀z,
      ‖spatialGaussianTensor A i j z‖≤B ∧
        ‖fderiv ℝ (spatialGaussianTensor A i j) z‖≤B := by
  obtain ⟨B,hB,hb⟩:=gaussianRealJet_uniform_bound lo hi hlo
  refine ⟨2*B^2,by positivity,?_⟩
  intro A hA i j z
  have hp:=hlo.trans_le hA.1
  have hprod (k l : Fin 4) : ‖gaussianRealJet A k z.1*gaussianRealJet A l z.2‖≤B^2:=by
    rw [norm_mul,pow_two]
    exact mul_le_mul (hb A hA k z.1) (hb A hA l z.2) (norm_nonneg _) hB
  refine ⟨(hprod i.castSucc j.castSucc).trans (by nlinarith [sq_nonneg B]),?_⟩
  have hx : ‖partialX (spatialGaussianTensor A i j) z‖≤B^2:=by
    rw [spatialGaussianTensor_partialX A hp];exact hprod i.succ j.castSucc
  have hy : ‖partialY (spatialGaussianTensor A i j) z‖≤B^2:=by
    rw [spatialGaussianTensor_partialY A hp];exact hprod i.castSucc j.succ
  exact (spatial_linear_norm_le _ _ _ (sq_nonneg B) (sq_nonneg B) hx hy).trans_eq (by ring)

theorem spatialGaussianTensor_uniform_L1_bound (lo : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀A : ℝ,lo≤A→∀i j : Fin 3,
      Integrable (spatialGaussianTensor A i j) volume ∧
        (∫z,‖spatialGaussianTensor A i j z‖)≤B := by
  obtain ⟨B,hB,hb⟩:=gaussianRealJet_uniform_L1_bound lo hlo
  refine ⟨B^2,sq_nonneg B,?_⟩
  intro A hA i j
  refine ⟨(hb A hA i).1.mul_prod (hb A hA j).1,?_⟩
  simp only [spatialGaussianTensor,norm_mul]
  change (∫z,‖gaussianRealJet A i.castSucc z.1‖*‖gaussianRealJet A j.castSucc z.2‖
    ∂(volume : Measure ℝ).prod volume)≤B^2
  rw [integral_prod_mul (fun x : ℝ=>‖gaussianRealJet A i.castSucc x‖)
    (fun x : ℝ=>‖gaussianRealJet A j.castSucc x‖)]
  exact (mul_le_mul (hb A hA i).2 (hb A hA j).2
    (integral_nonneg (fun _=>norm_nonneg _)) hB).trans_eq (by ring)

end
end LSV
