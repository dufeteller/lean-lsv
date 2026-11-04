import LSV.SpatialGaussianLawJets
import LSV.SpatialGaussianCompactLower

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- A common enlarged-Gaussian majorant for the first three real jets.
The coefficient depends only on a positive lower variance bound. -/
theorem gaussianRealJet_uniform_enlargement (lo : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀A : ℝ,lo≤A→∀i : Fin 3,∀x,
      |gaussianRealJet A i.castSucc x|≤B*gaussianPDFReal 0 (2*A).toNNReal x := by
  let c0:=Real.sqrt 2*scalarGaussianPolynomialConstant 0
  let c1:=Real.sqrt 2*scalarGaussianPolynomialConstant 1
  let c2:=Real.sqrt 2*(scalarGaussianPolynomialConstant 2+scalarGaussianPolynomialConstant 0)
  have hc0 : 0≤c0:=by dsimp [c0,scalarGaussianPolynomialConstant];positivity
  have hc1 : 0≤c1:=by dsimp [c1,scalarGaussianPolynomialConstant];positivity
  have hc2 : 0≤c2:=by dsimp [c2,scalarGaussianPolynomialConstant];positivity
  refine ⟨c0+c1/Real.sqrt lo+c2/lo,by positivity,?_⟩
  intro A hA i x
  have hp:=hlo.trans_le hA
  have hs:=Real.sqrt_le_sqrt hA
  have hslo:=Real.sqrt_pos.mpr hlo
  have hg:=gaussianPDFReal_nonneg 0 (2*A).toNNReal x
  fin_cases i
  · change |gaussianPDFReal 0 A.toNNReal x|≤_
    rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    have hh:=scalarGaussian_polynomial_enlargement 0 0 A x hp
    simp only [pow_zero,mul_one,one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by
      change c0≤c0+c1/Real.sqrt lo+c2/lo
      have h1 : 0≤c1/Real.sqrt lo:=by positivity
      have h2 : 0≤c2/lo:=by positivity
      linarith) hg)
  · change |scalarGaussianFirst 0 A x|≤_
    apply (scalarGaussianFirst_enlargement 0 A x hp).trans
    apply mul_le_mul_of_nonneg_right _ hg
    have hh:=div_le_div_of_nonneg_left hc1 hslo hs
    change c1/Real.sqrt A≤c0+c1/Real.sqrt lo+c2/lo
    have hz : 0≤c2/lo:=div_nonneg hc2 hlo.le
    linarith
  · change |scalarGaussianSecond 0 A x|≤_
    apply (scalarGaussianSecond_enlargement 0 A x hp).trans
    apply mul_le_mul_of_nonneg_right _ hg
    have hh:=div_le_div_of_nonneg_left hc2 hlo hA
    change c2/A≤c0+c1/Real.sqrt lo+c2/lo
    have hz : 0≤c1/Real.sqrt lo:=div_nonneg hc1 hslo.le
    linarith

/-- A common integrable envelope for all true spatial jets through order2. -/
theorem spatialGaussianJet_uniform_enlargement (lo : ℝ) (hlo : 0<lo) :
    ∃B : ℝ,0≤B ∧ ∀A : ℝ,lo≤A→∀i : Fin 6,∀z,
      |spatialGaussianJet A i z|≤B*spatialGaussianKernel (2*A) z := by
  obtain ⟨B,hB,hb⟩:=gaussianRealJet_uniform_enlargement lo hlo
  refine ⟨B^2,sq_nonneg _,?_⟩
  intro A hA i z
  have hx:=hb A hA (spatialGaussianJetOrders i).1 z.1
  have hy:=hb A hA (spatialGaussianJetOrders i).2 z.2
  have hh:=mul_le_mul hx hy (abs_nonneg _) (mul_nonneg hB (gaussianPDFReal_nonneg _ _ _))
  change |gaussianRealJet A _ z.1*gaussianRealJet A _ z.2|≤_
  rw [abs_mul]
  apply hh.trans_eq
  rw [spatialGaussianKernel_eq_tensor (2*A) (by linarith [hlo])]
  change (B*gaussianPDFReal 0 (2*A).toNNReal z.1)*(B*gaussianPDFReal 0 (2*A).toNNReal z.2)=
    B^2*(gaussianPDFReal 0 (2*A).toNNReal z.1*gaussianPDFReal 0 (2*A).toNNReal z.2)
  ring

/-- Joint continuity of the true Gaussian jets at positive variance. -/
theorem spatialGaussianJet_joint_continuousOn (i : Fin 6) :
    ContinuousOn (fun w : ℝ×(ℝ×ℝ)=>spatialGaussianJet w.1 i w.2)
      {w : ℝ×(ℝ×ℝ)|0<w.1} := by
  intro w hw
  apply ContinuousAt.continuousWithinAt
  have h : 0<w.1:=hw
  have hpdf1 : ContinuousAt (fun v : ℝ×(ℝ×ℝ)=>gaussianPDFReal 0 v.1.toNNReal v.2.1) w:=by
    unfold gaussianPDFReal
    fun_prop (disch:=positivity)
  have hpdf2 : ContinuousAt (fun v : ℝ×(ℝ×ℝ)=>gaussianPDFReal 0 v.1.toNNReal v.2.2) w:=by
    unfold gaussianPDFReal
    fun_prop (disch:=positivity)
  fin_cases i
  · exact hpdf1.mul hpdf2
  · change ContinuousAt (fun v : ℝ×(ℝ×ℝ)=>scalarGaussianFirst 0 v.1 v.2.1*gaussianPDFReal 0 v.1.toNNReal v.2.2) w
    unfold scalarGaussianFirst
    fun_prop (disch:=positivity)
  · change ContinuousAt (fun v : ℝ×(ℝ×ℝ)=>gaussianPDFReal 0 v.1.toNNReal v.2.1*scalarGaussianFirst 0 v.1 v.2.2) w
    unfold scalarGaussianFirst
    fun_prop (disch:=positivity)
  · change ContinuousAt (fun v : ℝ×(ℝ×ℝ)=>scalarGaussianSecond 0 v.1 v.2.1*gaussianPDFReal 0 v.1.toNNReal v.2.2) w
    unfold scalarGaussianSecond
    fun_prop (disch:=positivity)
  · change ContinuousAt (fun v : ℝ×(ℝ×ℝ)=>scalarGaussianFirst 0 v.1 v.2.1*scalarGaussianFirst 0 v.1 v.2.2) w
    unfold scalarGaussianFirst
    fun_prop (disch:=positivity)
  · change ContinuousAt (fun v : ℝ×(ℝ×ℝ)=>gaussianPDFReal 0 v.1.toNNReal v.2.1*scalarGaussianSecond 0 v.1 v.2.2) w
    unfold scalarGaussianSecond
    fun_prop (disch:=positivity)

end
end LSV
